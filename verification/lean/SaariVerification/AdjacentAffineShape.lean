import Mathlib.Tactic

/-!
Affine limiting coordinates for the higher-order adjacent case.
-/
namespace SaariVerification

/-- If the only permitted roots are zero and one, two affine
    functions separated by `a * t` have two possible forms at
    a nonzero common value at zero. -/
theorem adjacent_affine_options {K : Type*} [Field K] (a u v : K)
    (ha : a ≠ 0) (hv : v ≠ 0)
    (h₀ : ∀ t, u ≠ 0 → u * t + v = 0 → t = 0 ∨ t = 1)
    (h₁ : ∀ t, u - a ≠ 0 → (u - a) * t + v = 0 → t = 0 ∨ t = 1) :
    (u = 0 ∧ v = a) ∨ (u = a ∧ v = -a) := by
  have hRoot (s : K) (hs : s ≠ 0)
      (h : ∀ t, s * t + v = 0 → t = 0 ∨ t = 1) : s + v = 0 := by
    have ht : s * (-v / s) + v = 0 := by
      rw [mul_comm, div_mul_cancel₀ _ hs, neg_add_cancel]
    rcases h _ ht with hZero | hOne
    · rw [hZero, mul_zero, zero_add] at ht
      exact (hv ht).elim
    · rwa [hOne, mul_one] at ht
  by_cases hu : u = 0
  · left
    have hna : u - a ≠ 0 := by rw [hu, zero_sub]; exact neg_ne_zero.mpr ha
    have h := hRoot (u - a) hna (fun t => h₁ t hna)
    exact ⟨hu, by linear_combination h - hu⟩
  · right
    have h := hRoot u hu (fun t => h₀ t hu)
    have hua : u = a := by
      by_contra! he
      have hna : u - a ≠ 0 := sub_ne_zero.mpr he
      have hh := hRoot (u - a) hna (fun t => h₁ t hna)
      apply ha
      linear_combination h - hh
    exact ⟨hua, by linear_combination h - hua⟩

/-- Two varying large components with different roots have one
    normalized affine configuration compatible with the inertia. -/
theorem adjacent_affine_inertia_distinct_roots {K : Type*} [Field K] [CharZero K]
    (a b I : K) (ha : a ≠ 0) (hb : b ≠ 0) (x y : K → K)
    (hx : x = (fun _ => a) ∨ x = (fun t => a * (t - 1)))
    (hy : y = (fun _ => -b) ∨ y = (fun t => b * t))
    (hInertia : ∀ t,
      3 * x t * y t - (a * t) * y t - (b * (t - 1)) * x t - (a * t) * (b * (t - 1)) = 4 * I) :
    x = (fun t => a * (t - 1)) ∧ y = (fun t => b * t) ∧ a * b = -4 * I := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · have h₀ := hInertia 0
    have h₂ := hInertia 2
    norm_num at h₀ h₂
    exact (hab (by linear_combination (h₀ - h₂) / 2)).elim
  · subst y
    have h₀ := hInertia 0
    have h₁ := hInertia 1
    norm_num at h₀ h₁
    exact (hab (by linear_combination h₁ - h₀)).elim
  · subst x
    have h₀ := hInertia 0
    have h₁ := hInertia 1
    norm_num at h₀ h₁
    exact (hab (by linear_combination h₀ - h₁)).elim
  · refine ⟨hx, hy, ?_⟩
    have h := hInertia 0
    rw [hx, hy] at h
    norm_num at h
    linear_combination -h

/-- Two varying large components with the same root give no
    normalized affine configuration of constant inertia. -/
theorem adjacent_affine_inertia_same_root_false {K : Type*} [Field K] [CharZero K]
    (a b I : K) (ha : a ≠ 0) (hb : b ≠ 0) (x y : K → K)
    (hx : x = (fun _ => a) ∨ x = (fun t => a * (t - 1)))
    (hy : y = (fun _ => b) ∨ y = (fun t => b * (t - 1)))
    (hInertia : ∀ t, 3 * x t * y t - (a * t) * y t - (b * t) * x t - (a * t) * (b * t) = 4 * I) :
    False := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    have h₀ := hInertia 0 <;> have h₁ := hInertia 1 <;> norm_num at h₀ h₁
  · exact hab (by linear_combination (h₀ - h₁) / 3)
  · exact hab (by linear_combination h₁ - h₀)
  · exact hab (by linear_combination h₁ - h₀)
  · exact hab (by linear_combination (h₀ - h₁) / 4)

/-- When the second large component is constant, inertia and the
    absence of a third identically vanishing edge determine the shape. -/
theorem adjacent_affine_inertia_constant_second {K : Type*} [Field K] [CharZero K]
    (a b I s d : K) (ha : a ≠ 0) (x : K → K)
    (hx : x = (fun _ => a) ∨ x = (fun t => a * (t - 1)))
    (hEdge : ∃ t, s * t + d ≠ b)
    (hInertia : ∀ t,
      3 * x t * (s * t + d) - (a * t) * (s * t + d) - b * x t - (a * t) * b = 4 * I) :
    x = (fun _ => a) ∧ s = 0 ∧ d = -b ∧ a * b = -I := by
  have hSlope : s = 0 := by
    apply (mul_eq_zero.mp (show a * s = 0 from ?_)).resolve_left ha
    rcases hx with rfl | rfl <;>
      have h₀ := hInertia 0 <;> have h₁ := hInertia 1 <;> have h₂ := hInertia 2 <;>
      norm_num at h₀ h₁ h₂
    · linear_combination (2 * h₁ - h₀ - h₂) / 2
    · linear_combination (h₀ - 2 * h₁ + h₂) / 4
  subst s
  rcases hx with rfl | rfl <;> have h₀ := hInertia 0 <;> have h₁ := hInertia 1 <;> norm_num at h₀ h₁
  · have hProd : a * (d + b) = 0 := by linear_combination h₀ - h₁
    have hd : d = -b := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hProd).resolve_left ha)
    rw [hd] at h₀
    exact ⟨rfl, rfl, hd, by linear_combination -h₀ / 4⟩
  · have hProd : a * (d - b) = 0 := by linear_combination (h₁ - h₀) / 2
    have hd : d = b := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left ha)
    obtain ⟨t, ht⟩ := hEdge
    exact (ht (by simp [hd])).elim

private theorem affine_options_of_exterior_roots {K : Type*} [Field K]
    (a : K) (ha : a ≠ 0) (x : K → K) (hx : ∃ s c : K, x = fun t => s * t + c)
    (hx₀ : x 0 ≠ 0) (hRoot : ∀ t, x t = 0 → t = 0 ∨ t = 1)
    (hGap : ∀ t, x t - a * t = 0 → t = 0 ∨ t = 1) :
    x = (fun _ => a) ∨ x = (fun t => a * (t - 1)) := by
  obtain ⟨s, c, rfl⟩ := hx
  have hc : c ≠ 0 := by simpa using hx₀
  rcases adjacent_affine_options a s c ha hc (fun t _ h => hRoot t h)
      (fun t _ h => hGap t (by linear_combination h)) with ⟨hs, hc'⟩ | ⟨hs, hc'⟩
  · left
    funext t
    simp [hs, hc']
  · right
    funext t
    rw [hs, hc']
    ring

/-- With the first large component proportional to the normalized parameter,
    the exterior root restrictions and constant inertia leave two shapes. -/
theorem adjacent_normalized_affine_shapes {K : Type*} [Field K] [CharZero K]
    (a I : K) (ha : a ≠ 0) (hI : I ≠ 0) (l x y : K → K)
    (hl : ∃ s c : K, l = fun t => s * t + c)
    (hx : ∃ s c : K, x = fun t => s * t + c)
    (hy : ∃ s c : K, y = fun t => s * t + c)
    (hL : ∃ t, l t ≠ 0) (hRootsL : ∀ t, l t = 0 → t = 0 ∨ t = 1)
    (hRoots : ∀ t, t ≠ 0 → t ≠ 1 →
      x t ≠ 0 ∧ y t ≠ 0 ∧ x t - a * t ≠ 0 ∧ y t - l t ≠ 0)
    (hInertia : ∀ t, 3 * x t * y t - (a * t) * y t - l t * x t - (a * t) * l t = 4 * I) :
    (∃ b : K, b ≠ 0 ∧ l = (fun t => b * (t - 1)) ∧
      x = (fun t => a * (t - 1)) ∧ y = (fun t => b * t)) ∨
    (∃ b : K, b ≠ 0 ∧ l = (fun _ => b) ∧ x = (fun _ => a) ∧ y = (fun _ => -b)) := by
  have hFour : (4 : K) * I ≠ 0 := mul_ne_zero (by norm_num) hI
  have hX₀ : x 0 ≠ 0 := by
    intro h
    exact hFour (by simpa [h] using (hInertia 0).symm)
  have hY {t : K} (hlt : l t = 0) : y t ≠ 0 := by
    intro h
    exact hFour (by simpa [h, hlt] using (hInertia t).symm)
  have hRestricted (t : K) (h : ¬(x t ≠ 0 ∧ y t ≠ 0 ∧
      x t - a * t ≠ 0 ∧ y t - l t ≠ 0)) : t = 0 ∨ t = 1 := by
    by_contra! hn
    exact h (hRoots t hn.1 hn.2)
  have hX := affine_options_of_exterior_roots a ha x hx hX₀
    (fun t h => hRestricted t (fun hn => hn.1 h))
    (fun t h => hRestricted t (fun hn => hn.2.2.1 h))
  obtain ⟨b, c, hlEq⟩ := hl
  by_cases hb : b = 0
  · have hlConst : l = (fun _ => c) := by rw [hlEq, hb]; simp
    have hc : c ≠ 0 := by obtain ⟨t, ht⟩ := hL; rwa [hlConst] at ht
    obtain ⟨s, d, rfl⟩ := hy
    have hEdge : ∃ t : K, s * t + d ≠ c :=
      ⟨2, fun he => (hRoots 2 (by norm_num) (by norm_num)).2.2.2
        (by rw [hlConst]; exact sub_eq_zero.mpr he)⟩
    obtain ⟨hx', hs, hd, _⟩ := adjacent_affine_inertia_constant_second a c I s d ha x hX hEdge
      (by simpa only [hlConst] using hInertia)
    exact Or.inr ⟨c, hc, hlConst, hx', by simp [hs, hd]⟩
  · let t := -c / b
    have ht : l t = 0 := by
      rw [hlEq]
      change b * (-c / b) + c = 0
      rw [mul_comm, div_mul_cancel₀ _ hb, neg_add_cancel]
    rcases hRootsL t ht with h₀ | h₁
    · have hc : c = 0 := by simpa [h₀, hlEq] using ht
      have hlSame : l = (fun t => b * t) := by rw [hlEq, hc]; simp
      have hY' := affine_options_of_exterior_roots b hb y hy (hY (h₀ ▸ ht))
        (fun t he => hRestricted t (fun hn => hn.2.1 he))
        (fun t he => hRestricted t (fun hn => hn.2.2.2 (by simpa only [hlSame] using he)))
      exact (adjacent_affine_inertia_same_root_false a b I ha hb x y hX hY'
        (by simpa only [hlSame] using hInertia)).elim
    · have hc : c = -b := by
        have h := ht
        rw [h₁, hlEq] at h
        change b * 1 + c = 0 at h
        rw [mul_one] at h
        linear_combination h
      have hlDistinct : l = (fun t => b * (t - 1)) := by
        rw [hlEq, hc]
        funext t
        ring
      let Y := fun t : K => y (1 - t)
      have hyAffine : ∃ s c : K, Y = fun t => s * t + c := by
        obtain ⟨s, c, hy⟩ := hy
        refine ⟨-s, s + c, ?_⟩
        funext t
        dsimp only [Y]
        rw [hy]
        ring
      have hReflect {t : K} (he : 1 - t = 0 ∨ 1 - t = 1) : t = 0 ∨ t = 1 := by
        rcases he with h | h
        · exact Or.inr (by linear_combination -h)
        · exact Or.inl (by linear_combination -h)
      have hY' : Y 0 ≠ 0 := by simpa [Y] using hY (h₁ ▸ ht)
      have hYOptions := affine_options_of_exterior_roots (-b) (neg_ne_zero.mpr hb)
        Y hyAffine hY' (fun t he => hReflect (hRestricted (1 - t) (fun hn => hn.2.1 he)))
        (fun t he => hReflect (hRestricted (1 - t) (fun hn => hn.2.2.2 (by
          dsimp only [Y] at he
          rw [hlDistinct]
          linear_combination he))))
      have hYOptions' : y = (fun _ => -b) ∨ y = (fun t => b * t) := by
        rcases hYOptions with h | h
        · left
          funext t
          have e := congrFun h (1 - t)
          simpa [Y] using e
        · right
          funext t
          have e := congrFun h (1 - t)
          change y (1 - (1 - t)) = -b * (1 - t - 1) at e
          rw [show (1 : K) - (1 - t) = t by ring] at e
          linear_combination e
      obtain ⟨hx', hy', _⟩ := adjacent_affine_inertia_distinct_roots a b I ha hb x y hX hYOptions'
        (by simpa only [hlDistinct] using hInertia)
      exact Or.inl ⟨b, hb, hlDistinct, hx', hy'⟩

end SaariVerification
