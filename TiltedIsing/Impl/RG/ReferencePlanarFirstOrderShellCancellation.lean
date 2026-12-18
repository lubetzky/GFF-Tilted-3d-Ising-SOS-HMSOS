-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarBareQuarticMass
public import TiltedIsing.Impl.RG.ReferencePlanarFirstOrderQuadratic
import all TiltedIsing.Impl.RG.ReferencePlanarBareQuarticMass
import all TiltedIsing.Impl.RG.ReferencePlanarFirstOrderQuadratic
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import Mathlib.Tactic

/-! # Exact order-one cancellations before shell variation -/

public section

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- At a fixed square side the order-one quartic coefficient measure
is independent of the integrated band. All four fields are retained,
so the Gaussian potential is the only position-dependent factor. -/
theorem referencePlanar_p115_torusBareQuartic_eq_of_cutoffs
    (w t : ℝ) (hw : 0 < w) (ht : 0 < t) (ht₁ : 1 ≤ t)
    (M M' : ℕ) (h h' : ℤ) (N N' : ℕ) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    referenceUV_torusCoefficient (r := 1) (w*t) (mul_pos hw ht)
      (referencePlanar_widthTorusPotential t w ht hw) Fin.elim0 α M h N j =
    referenceUV_torusCoefficient (r := 1) (w*t) (mul_pos hw ht)
      (referencePlanar_widthTorusPotential t w ht hw) Fin.elim0 α M' h' N' j := by
  classical
  unfold referenceUV_torusCoefficient
  apply congrArg (fun C => referenceUV_symmetrizeCoefficient C Fin.elim0 α j)
  funext χ β a
  have hχ : χ = Fin.elim0 := Subsingleton.elim _ _
  subst χ
  unfold referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [referencePlanar_widthAnchoredLog_eq_lifted w t hw ht ht₁ M h N,
    referencePlanar_widthAnchoredLog_eq_lifted w t hw ht ht₁ M' h' N']
  simp only [referencePlanar_widthLiftedDensity, bareQuarticBandLogDensity_eq_constant]

/-- The order-one planar quartic measure has the same cutoff
independence as its square-torus counterpart. -/
theorem referencePlanar_p115_planarBareQuartic_eq_of_cutoffs
    (w : ℝ) (h h' : ℤ) (N N' : ℕ) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    referencePlanar_widthCoefficient (r := 1) w Fin.elim0 α h N j =
      referencePlanar_widthCoefficient (r := 1) w Fin.elim0 α h' N' j := by
  classical
  unfold referencePlanar_widthCoefficient
  apply congrArg (fun C => referenceUV_symmetrizeCoefficient C Fin.elim0 α j)
  funext χ β a
  have hχ : χ = Fin.elim0 := Subsingleton.elim _ _
  subst χ
  unfold referencePlanar_widthOrderedCoefficient
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_smul]
  apply Finset.sum_congr rfl
  intro s _
  have hd : referencePlanar_widthSelectedDensity w Fin.elim0 s a h N =
      referencePlanar_widthSelectedDensity w Fin.elim0 s a h' N' := by
    funext x
    simp only [referencePlanar_widthSelectedDensity, bareQuarticBandLogDensity_eq_constant]
  unfold referencePlanar_widthSelectedLog
  rw [hd]

/-- The quadratic and quartic order-one shell increments vanish as
measures on their respective charts, before taking variation. -/
theorem referencePlanar_p115_firstOrderShellIncrements_eq_zero
    (w t : ℝ) (hw : 0 < w) (ht : 0 < t) (ht₁ : 1 ≤ t)
    (M : ℕ) (h : ℤ) (N : ℕ) (hh : h + (N : ℤ) ≤ M)
    (α₂ : Fin 2 → Bool × Bool) (j₂ : Fin 2 ⊕ Fin 0)
    (α₄ : Fin 4 → Bool × Bool) (j₄ : Fin 4 ⊕ Fin 0) :
    let L := w*t
    let hL := mul_pos hw ht
    let v := referencePlanar_widthTorusPotential t w ht hw
    let T₂ (l : ℤ) (n : ℕ) := referenceUV_torusCoefficient (r := 1) L hL v Fin.elim0 α₂ M l n j₂
    let T₄ (l : ℤ) (n : ℕ) := referenceUV_torusCoefficient (r := 1) L hL v Fin.elim0 α₄ M l n j₄
    let P₂ (l : ℤ) (n : ℕ) := referencePlanar_widthCoefficient (r := 1) w Fin.elim0 α₂ l n j₂
    let P₄ (l : ℤ) (n : ℕ) := referencePlanar_widthCoefficient (r := 1) w Fin.elim0 α₄ l n j₄
    T₂ (h-1) (1+N) - T₂ h N = 0 ∧ P₂ (h-1) (1+N) - P₂ h N = 0 ∧
      T₄ (h-1) (1+N) - T₄ h N = 0 ∧ P₄ (h-1) (1+N) - P₄ h N = 0 := by
  intro L hL v T₂ T₄ P₂ P₄
  refine ⟨sub_eq_zero.mpr ?_, sub_eq_zero.mpr ?_, sub_eq_zero.mpr ?_, sub_eq_zero.mpr ?_⟩
  · exact (referencePlanar_p115_torusFirstOrderQuadratic_eq_zero L hL v M (h-1) (1+N)
      (by omega) α₂ j₂).trans
      (referencePlanar_p115_torusFirstOrderQuadratic_eq_zero L hL v M h N hh α₂ j₂).symm
  · exact (referencePlanar_p115_planarFirstOrderQuadratic_eq_zero w (h-1) (1+N) α₂ j₂).trans
      (referencePlanar_p115_planarFirstOrderQuadratic_eq_zero w h N α₂ j₂).symm
  · exact referencePlanar_p115_torusBareQuartic_eq_of_cutoffs w t hw ht ht₁ M M (h-1) h (1+N) N α₄ j₄
  · exact referencePlanar_p115_planarBareQuartic_eq_of_cutoffs w (h-1) h (1+N) N α₄ j₄

/-- At the empty band, a width-dependent planar connected coefficient
with at least two bare vertices vanishes. This is the initial condition
for the shell comparison at each coupling order above one. -/
theorem referencePlanar_p115_planarEmptyBand_eq_zero_of_two_vertices
    {r q f : ℕ} (hvertices : 2 ≤ r+q) (w : ℝ) (hw : 0 < w)
    (h : ℤ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    referencePlanar_widthCoefficient (r := r) w χ α h 0 j = 0 := by
  have : Nonempty (Fin (r+q)) := ⟨⟨0, by omega⟩⟩
  let P := referencePlanar_widthCoefficient (r := r) w χ α h 0 j
  have ht := referencePlanar_widthCoefficient_tendsto (r := r) w hw h.toNat h 0
    (by simpa only [Nat.cast_zero, add_zero] using Int.self_le_toNat h) χ α j
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hz : Tendsto (fun _ : ℕ => P.variation univ) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
    let R := referencePlanar_side k / w
    have hR : 0 < R := div_pos (referencePlanar_side_pos k) hw
    letI : Fact (0 < R) := ⟨hR⟩
    letI : Fact (0 < w*R) := ⟨mul_pos hw hR⟩
    let v := referencePlanar_widthTorusPotential R w hR hw
    have hv : Continuous v := (hpot R hR ((one_le_div hw).2 hk)).continuous
    change (P - referenceUV_torusCoefficient (r := r) (w*R) (mul_pos hw hR)
      v χ α h.toNat h 0 j).variation univ = _
    rw [referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices hvertices _ _ v hv, sub_zero]
  exact vectorMeasure_eq_zero_of_variation_univ_le_zero P
    (ge_of_tendsto hz (Eventually.of_forall fun _ => le_rfl))

end TiltedIsing.Impl.RG
