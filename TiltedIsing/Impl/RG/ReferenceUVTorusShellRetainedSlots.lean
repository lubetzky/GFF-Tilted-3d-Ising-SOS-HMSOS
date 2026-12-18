-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionCumulant
import Mathlib.Tactic

/-! # Retained slot assignments in a shell cumulant

Each incoming word has its own ordered slots. An assignment either
contracts a slot through the shell or places a labeled external probe
there. The probe weights factor over the incoming words.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A labeled external assignment separates the retained test from
the Gaussian word at each incoming block. This identity keeps all
slot assignments, including the zero terms corresponding to repeated
or unused external generators. -/
theorem referenceUV_shellCumulant_expand_retainedAssignments
    {r n d t : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin r → ℕ) (v : ∀ i, Fin (f i) → GeneratorSpace n)
    (e : Fin t → GeneratorSpace d)
    (ψ : ∀ i, Fin (f i) → Fin t → ℂ) :
    let B : ∀ i, Fin (f i) → Option (Fin t) → GeneratorSpace n × GeneratorSpace d :=
      fun i j k => k.elim (v i j, 0) (fun a => (0, e a))
    let w : ∀ i, Fin (f i) → Option (Fin t) → ℂ :=
      fun i j k => k.elim 1 (ψ i j)
    gaussianCovarianceJointCumulant C (fun i =>
      ExteriorAlgebra.ιMulti ℂ (f i) (fun j => (v i j, ∑ a, ψ i j a • e a))) =
      ∑ k : ∀ i, Fin (f i) → Option (Fin t),
        (∏ i, ∏ j, w i j (k i j)) •
          gaussianCovarianceJointCumulant C (fun i =>
            ExteriorAlgebra.ιMulti ℂ (f i) (fun j => B i j (k i j))) := by
  classical
  intro B w
  let F := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C) (V := Fin r)
  have hslot (i : Fin r) (j : Fin (f i)) :
      (v i j, ∑ a, ψ i j a • e a) = ∑ a : Option (Fin t), w i j a • B i j a := by
    rw [Fintype.sum_option]
    ext
    · simp [w, B, Prod.fst_sum, Prod.snd_sum]
    · simp [w, B, Prod.fst_sum, Prod.snd_sum]
  have hblock (i : Fin r) :
      ExteriorAlgebra.ιMulti ℂ (f i) (fun j => (v i j, ∑ a, ψ i j a • e a)) =
        ∑ k : Fin (f i) → Option (Fin t),
          (∏ j, w i j (k j)) • ExteriorAlgebra.ιMulti ℂ (f i) (fun j => B i j (k j)) := by
    simp_rw [hslot]
    exact ((ExteriorAlgebra.ιMulti ℂ (f i)).toMultilinearMap.map_sum
      (fun j a => w i j a • B i j a)).trans
      (Finset.sum_congr rfl fun k _ =>
        (ExteriorAlgebra.ιMulti ℂ (f i)).toMultilinearMap.map_smul_univ _ _)
  simp_rw [← firstSourceCumulantMultilinear_gaussian, hblock]
  change F (fun i => ∑ k : Fin (f i) → Option (Fin t),
    (∏ j, w i j (k j)) • ExteriorAlgebra.ιMulti ℂ (f i) (fun j => B i j (k j))) = _
  rw [F.map_sum]
  exact Finset.sum_congr rfl fun k _ => F.map_smul_univ _ _

end TiltedIsing.Impl.RG
