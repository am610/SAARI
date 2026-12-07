import Lake

open Lake DSL

/-- Certificate checking profile forwarded to SymLean (`kernel` checks every certificate inside
Lean 4.36.0's kernel with zero trust in external CAS or compiled evaluators). -/
def certificatesMode : String :=
  match (get_config? certificates).getD "kernel" with
  | "kernel" | "fast" | "native" => "kernel"
  | value => panic! s!"Unknown certificates profile '{value}'; use kernel or fast"

package SaariSymLean where
  version := v!"0.1.0"

require SymLean from git "https://github.com/lean-dojo/SymLean.git" @ "main"
  with NameMap.empty.insert `certificates certificatesMode

require floatlib from git "https://github.com/lean-dojo/FloatLib.git" @ "main"

require "leanprover-community" / mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

def symLeanArgs : Array String := #[
  "-Dpp.unicode.fun=true",
  "-DautoImplicit=false",
  "-DrelaxedAutoImplicit=false",
  "-DwarningAsError=true",
  "-Dweak.cega.nativeCertificates=false"
]

@[default_target]
lean_lib SaariSymLean where
  globs := #[.andSubmodules `SaariSymLean]
  moreLeanArgs := symLeanArgs
