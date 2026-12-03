# How `plate1_what_is_saari.png` Is Generated (Step-by-Step Replication & Modification Guide)

- **Rendered Image:** [`../assets/story_figures/plate1_what_is_saari.png`](../assets/story_figures/plate1_what_is_saari.png) (`2916 × 1692` px, `16 × 9.2 in` at `180 DPI` with `0.1 in` pad)
- **Original Multi-Plate Script:** [`../assets/generate_story_figures.py`](../assets/generate_story_figures.py) (`make_plate1_what_is_saari()`, lines 85–227)
- **Standalone Customizable Script:** [`../assets/generate_plate1_what_is_saari.py`](../assets/generate_plate1_what_is_saari.py)

---

## 1. Quick-Start Reproduction (Exact Copy in 2 Seconds)

Only `numpy` and `matplotlib` are required to render Plate 1 (no Singular or FLINT needed):

```bash
# Option A: Run the standalone parameterized script (regenerates plate1_what_is_saari.png only)
python3 assets/generate_plate1_what_is_saari.py

# Option B: Regenerate all 7 narrative story plates (requires numpy, scipy, matplotlib)
python3 assets/generate_story_figures.py
```

To export a **300 DPI print version + PDF** or experiment with camera angles without overwriting the original file:

```bash
python3 assets/generate_plate1_what_is_saari.py \
  --dpi 300 --pdf \
  --output /tmp/plate1_highres.png
```

---

The [rotating HTML plate](../animations/plate1_quartets.html) reads its two 3D scenes from the same geometry as the PNG. Select a panel to rotate it on its own or to download its looping GIF and three-turn MOV. Select “Play the Newtonian orbits” to see the equal-mass trajectories with a fixed overhead camera. To regenerate the player data and all six exports, run `python -m animations.render_plate1` from the project root with NumPy, SciPy, Matplotlib, Playwright, Chrome or Chromium, and FFmpeg installed.

## 2. Step-by-Step Breakdown of How Plate 1 Is Built

Plate 1 is constructed purely in **Matplotlib (`mpl_toolkits.mplot3d` + a 2D vector overlay layer)**—there is no external 3D renderer (Blender/Maya) or raster post-processing, which makes every element easy to edit in Python.

### Step 1 — Deep-Space Canvas & Editorial Header
- Creates a `16 × 9.2` inch figure on a near-black `#020409` background (`BG_BLACK`) using `DejaVu Sans`.
- Places the bold all-caps display headline (`"WHAT IS THE IMPOSSIBLE DANCE?"`, `33 pt`, `fontweight="black"`) at `(x=0.045, y=0.915)` and two balanced deck paragraphs beneath it at `(0.045, 0.850)` and `(0.495, 0.850)` in muted slate-blue (`#9bb0cc`).

### Step 2 — Shared 3D Polar Wireframe Mesh (`R, TH`)
Both funnels start from the same polar coordinate grid on an annulus $r \in [0.15, 3.0]$, $\theta \in [0, 2\pi]$:
```python
r = np.linspace(0.15, 3.0, 55)       # 55 concentric radial rings
th = np.linspace(0, 2 * np.pi, 90)   # 90 azimuthal spokes
R, TH = np.meshgrid(r, th)
X, Y = R * np.cos(TH), R * np.sin(TH)
```
When passed to `ax.plot_surface(..., rstride=3, cstride=3, edgecolor=..., linewidth=0.38, alpha=0.58)`, Matplotlib automatically draws every 3rd radial circle and every 3rd angular spoke as a glowing blue coordinate web over translucent dark-blue surface quads (`#0d4f8b`).

### Step 3 — Left 3D Panel (`ax1`): Allowed Rigid Pinwheel
Positioned at `[0.02, 0.19, 0.46, 0.62]` with `projection="3d"`:
1. **Axisymmetric Potential Funnel:**
   $$Z_1(R) = -1.35\,e^{-0.55 R^2}$$
   Because a relative equilibrium rotates rigidly without changing shape, the bowl is smooth and rotationally symmetric.
2. **Neon "Glow" Constant-Inertia Ring ($r_0 = 1.45$):**
   Drawn by plotting the **same 3D circle twice**:
   - Crisp inner core: `lw=2.5, alpha=0.95, color="#38d9ff"`
   - Soft outer bloom: `lw=7.0, alpha=0.20, color="#38d9ff"`
3. **Centered Equilateral Triangle of 4 Stars + Rotation Arcs:**
   - Three outer stars sit at $\theta_k = 0.25 + \frac{2\pi k}{3}$ ($k=0,1,2$) on $r_0 = 1.45$, and the fourth sits at the center $(0, 0)$.
   - Dashed cyan lines (`ls="--"`) connect the outer triangle; dotted spokes (`ls=":"`) connect to the center.
   - Short golden circular arcs (`color="#ffd166", lw=3.0`) behind each outer star indicate uniform rigid spin.
   - Each star is drawn with two overlapping `ax1.scatter` calls (`s=420, alpha=0.22` halo + `s=150` bright core).

### Step 4 — Right 3D Panel (`ax2`): Forbidden Shape-Shifting Quartet & 8th-Order Ripple
Positioned at `[0.50, 0.19, 0.48, 0.62]` with `projection="3d"`:
1. **Spiral Quadrupole-Rippled Surface:**
   $$Z_2(R, \Theta) = -1.05\,e^{-0.5 R^2} + A_{\text{ripple}}\sin(3.4 R - 2\Theta)\,e^{-0.18(R - 1.3)^2}$$
   with default $A_{\text{ripple}} = 0.24$. The $\sin(3.4 R - 2\Theta)$ term creates a two-armed ($m = 2$) spiral wave packet localized near $R \approx 1.3$.
2. **Reference Ring vs. Quadrupole-Warped Coral Ring:**
   - Plots the original constant-inertia circle $r_0 = 1.45$ as a faint dashed grey ring (`ls="--"`).
   - Overlays a quadrupole-stretched ring
     $$r_{\text{warp}}(\theta) = r_0\bigl(1 + 0.28\cos(2\theta - 0.6)\bigr)$$
     lifted onto $Z_2(r_{\text{warp}}, \theta) + 0.09$ using the same two-pass neon glow technique in coral (`#ff5e6c`).
3. **Motion-Blurred Displaced Quartet:**
   - Places 4 stars (`s_coords`) where two opposite stars have swung outward ($\approx \pm 1.85$) while the other pair has pulled inward ($\approx \pm 0.95$).
   - Loops `k = 1, 2, 3` inward along each star's radial vector (`1 - 0.08 * k`) with fading amber scatters (`alpha = 0.12, 0.24, 0.42`) to create a clean motion-blur trail.

### Step 5 — Matching 3D Camera & Bounds
Both `ax1` and `ax2` lock identical camera angles and 3D bounding boxes so their scale matches visually:
```python
ax.view_init(elev=32, azim=-55)
ax.set_xlim(-2.6, 2.6); ax.set_ylim(-2.6, 2.6); ax.set_zlim(-1.8, 0.9)
ax.set_axis_off()
```

### Step 6 — Sharp 2D Full-Figure Overlay (`ov = fig.add_axes([0, 0, 1, 1])`)
Instead of using `ax1.text3D` (which suffers from 3D depth-sorting glitches and perspective blur), a transparent 2D normalized `[0, 1] × [0, 1]` axis `ov` is stacked on top of the whole figure:
- Draws the giant `1` and `2` markers (`44 pt`).
- Runs `callout(x0, y0, x1, y1, text, col)` to draw crisp straight leader pointers from `(x0, y0)` (marked with a dot on the 3D funnel) up to the bold label at `(x1, y1)`.
- Places the numbered bottom captions (`y = 0.145`) and cyan summary footer (`y = 0.035`).

---

## 3. Modification Cookbook (Where to Edit Common Things)

In [`../assets/generate_plate1_what_is_saari.py`](../assets/generate_plate1_what_is_saari.py):

| What you want to change | Flag or variable in `generate_plate1_what_is_saari.py` |
| --- | --- |
| **Higher print resolution (e.g., 4800×2760 px)** | Pass `--dpi 300` (and `--pdf` for PDF output) |
| **3D viewing angle** | Pass `--elev 40 --azim -45` (higher `elev` looks more top-down into the funnel) |
| **Strength of the spiral wave on Panel 2** | Pass `--ripple-amp 0.35` (or `0.0` for a smooth bowl) |
| **How oval/stretched the coral ring is** | Pass `--warp-amp 0.36` |
| **Mesh density of the blue gridlines** | Edit `n_radial` / `n_azimuthal` in `Plate1Config`, or `rstride` / `cstride` in `plot_surface` |
| **Switch to a white textbook background** | Change `bg_black="#ffffff"`, `text_white="#111827"`, `text_muted="#475569"`, `surface_face="#dbeafe"` in `Plate1Config` |
| **Reposition the 4 leader callout pointers** | Adjust `(x0, y0, x1, y1)` in the four `callout(...)` lines (`x0, y0` is the dot tip; `x1, y1` is the text label) |
| **Use exact DOP853 simulated star positions on Panel 2** | Replace the deforming panel’s `"stars"` array in `plate1_geometry()` with `q = integrate_false_lead()` coordinates at e.g. `t = 0.65` scaled by `1.45 / (1/np.sqrt(3))` |
