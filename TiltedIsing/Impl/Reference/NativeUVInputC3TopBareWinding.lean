-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCoefficientVolume
public import TiltedIsing.Impl.Reference.NativeUVInputC3BareStart
import all TiltedIsing.Impl.RG.ReferencePlanarBareQuarticMass
import TiltedIsing.Impl.RG.ReferencePlanarBareQuarticDefect
import all TiltedIsing.Impl.RG.ReferencePlanarFirstOrderQuadratic
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopResidualWinding
import TiltedIsing.Impl.Reference.NativeUVInputC3TopLiftedCoefficient
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import TiltedIsing.Impl.Reference.NativeUVInputC3TopTorusShell
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem nativeTorus_bareQuartic_independent
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (t t' : NativeUVC3TopDilation) (h M h' M' : ℕ)
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    nativeUVC3TopCoefficient L w hL hw t h M 1 Fin.elim0 α j =
      nativeUVC3TopCoefficient L w hL hw t' h' M' 1 Fin.elim0 α j := by
  classical
  unfold nativeUVC3TopCoefficient
  apply congrArg (fun C => referenceUV_symmetrizeCoefficient C Fin.elim0 α j)
  funext χ β k
  rw [show χ = Fin.elim0 from Subsingleton.elim _ _]
  rw [nativeUVC3TopOrderedCoefficient_eq_liftedSelectedDensity L w hL hw hv,
    nativeUVC3TopOrderedCoefficient_eq_liftedSelectedDensity L w hL hw hv]
  apply congrArg (fun μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ =>
    (((1 : ℕ).factorial : ℂ)*((0 : ℕ).factorial : ℂ))⁻¹ • μ)
  apply Finset.sum_congr rfl
  intro s _
  simp only [nativeUVC3TopLiftedSelectedDensity, bareQuarticBandLogDensity_eq_constant]

private theorem nativePlane_bareQuartic_eq_reference
    (w : ℝ) (t : NativeUVC3TopDilation) (h M : ℕ)
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    nativeUVC3TopPlaneCoefficient (r := 1) t w h M Fin.elim0 α j =
      referencePlanar_widthCoefficient (r := 1) w Fin.elim0 α (M : ℤ) 0 j := by
  classical
  unfold nativeUVC3TopPlaneCoefficient referencePlanar_widthCoefficient
  apply congrArg (fun C => referenceUV_symmetrizeCoefficient C Fin.elim0 α j)
  funext χ β k
  rw [show χ = Fin.elim0 from Subsingleton.elim _ _]
  unfold nativeUVC3TopPlaneOrderedCoefficient referencePlanar_widthOrderedCoefficient
  apply congrArg (fun μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ =>
    (((1 : ℕ).factorial : ℂ)*((0 : ℕ).factorial : ℂ))⁻¹ • μ)
  apply Finset.sum_congr rfl
  intro s _
  have hDensity : nativeUVC3TopPlaneSelectedDensity t w h M Fin.elim0 s k =
      referencePlanar_widthSelectedDensity w Fin.elim0 s k (M : ℤ) 0 := by
    funext x
    simp only [referencePlanar_widthSelectedDensity, nativeUVC3TopPlaneSelectedDensity,
      bareQuarticBandLogDensity_eq_constant]
  rw [referencePlanar_widthSelectedLog, hDensity]

private theorem nativePotential_eq_widthTorus (w R : ℝ) (hw : 0 < w) (hR : 0 < R) :
    nativeUVTorusPotential (w*R) w (mul_pos hw hR) hw =
      referencePlanar_widthTorusPotential R w hR hw := by
  let : Fact (0 < w*R) := ⟨mul_pos hw hR⟩
  let : Fact (0 < R) := ⟨hR⟩
  funext x
  rw [← referenceUV_squareCellLift_quotient (w*R) x]
  exact (congrFun (nativeUVTorusPotential_lift (w*R) w (mul_pos hw hR) hw) _).trans
    (congrFun (referencePlanar_widthTorusPotential_lift R w hR hw) _).symm

/-- The actual native bare quartic is the exact signed periodization
of the corresponding plane coefficient at any transported upper cutoff. -/
theorem nativeUVC3Top_bareQuartic_eq_wrapped
    (w R : ℝ) (hw : 0 < w) (hR : 0 < R) (hR₁ : 1 ≤ R)
    (t : NativeUVC3TopDilation) (h M : ℕ)
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    let L := w*R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    nativeUVC3TopCoefficient L w hL hw t h M 1 Fin.elim0 α j =
      referenceUV_wrappedCoefficientReanchor L j
        (nativeUVC3TopPlaneCoefficient (r := 1) t w h M Fin.elim0 α j) := by
  intro L hL
  let : Fact (0 < L) := ⟨hL⟩
  let : Fact (0 < R) := ⟨hR⟩
  have hV := nativePotential_eq_widthTorus w R hw hR
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hv : Continuous (nativeUVTorusPotential L w hL hw) :=
    hV ▸ (hpot R hR hR₁).continuous
  rw [nativeTorus_bareQuartic_independent L w hL hw hv t ⟨1, by norm_num⟩ h M M M,
    nativeUVC3TopCoefficient_unit_emptyBand, nativePlane_bareQuartic_eq_reference, hV]
  exact referencePlanar_p115_bareQuartic_eq_wrapped w R hw hR hR₁ M M 0 (by simp) α j

private theorem oddFourier_zero (f : (ℝ × ℝ) → ℂ) (hf : Function.Odd f) :
    shellInverseFourierInterpolation f 0 = 0 := by
  have hz := shellInverseFourierInterpolation_odd_of_odd _ hf 0
  rw [neg_zero] at hz
  exact neg_eq_self.mp hz.symm

private theorem oddFourier_images_zero (L : ℝ) (f : (ℝ × ℝ) → ℂ) (hf : Function.Odd f) :
    (∑' z : ℤ × ℤ, referenceDensityTorusImageSign z *
      shellInverseFourierInterpolation f (-(0+(L*(z.1 : ℝ), L*(z.2 : ℝ))))) = 0 := by
  let F (z : ℤ × ℤ) := referenceDensityTorusImageSign z *
    shellInverseFourierInterpolation f (-(0+(L*(z.1 : ℝ), L*(z.2 : ℝ))))
  have hF (z) : F (-z) = -F z := by
    dsimp only [F]
    rw [referenceDensityTorusImageSign_neg]
    simp only [zero_add, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, mul_neg]
    have ha : (-( -(L*(z.1 : ℝ)), -(L*(z.2 : ℝ))) : ℝ × ℝ) =
        -(-(L*(z.1 : ℝ), L*(z.2 : ℝ))) := rfl
    rw [ha, shellInverseFourierInterpolation_odd_of_odd _ hf]
    simp
  have hz := (Equiv.neg (ℤ × ℤ)).tsum_eq F
  simp_rw [Equiv.neg_apply, hF, tsum_neg] at hz
  exact neg_eq_self.mp hz

private theorem nativeBand_zero_at_origin
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M)
    (ω : Bool) :
    nativeUVC3TopSpatialBand L hL t h M ω 0 = 0 ∧ nativeUVC3TopPlaneBand t h M ω 0 = 0 := by
  have hm (q : ℝ × ℝ) : momentumNorm (-q) = momentumNorm q := by
    simp [momentumNorm]
  have hd (q : ℝ × ℝ) : referenceDensityShellDispersion ω (-q) =
      -referenceDensityShellDispersion ω q := by
    cases ω <;> simp [referenceDensityShellDispersion, referenceDensityDiracDispersion] <;> ring
  have hreg (k : ℤ) : Function.Odd (nativeUVC3ShellPropagator k ω) := by
    intro q
    simp only [nativeUVC3ShellPropagator, hm, hd, div_neg]
  have htop : Function.Odd (nativeUVC3TopShellPropagator t M ω) := by
    intro q
    simp only [nativeUVC3TopShellPropagator, hm, hd, div_neg]
  constructor
  · rw [nativeTopBand_eq_shellSum L hL t h M hh]
    have htop₀ : nativeUVC3TopShellKernel L hL t M ω 0 = 0 := by
      rw [nativeUVC3TopShell_eq_reflected_image]
      exact oddFourier_images_zero L _ htop
    rw [htop₀, add_zero]
    apply Finset.sum_eq_zero
    intro j _
    rw [nativeUVC3FiniteShell_eq_reflected_image _ _ _ _ (by exact_mod_cast Nat.sub_le M j.val)]
    exact oddFourier_images_zero L _ (hreg _)
  · unfold nativeUVC3TopPlaneBand
    simp only [neg_zero, oddFourier_zero _ htop, add_zero]
    exact Finset.sum_eq_zero (fun _ _ => oddFourier_zero _ (hreg _))

private theorem nativeFirstOrderQuadratic_eq_zero
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M)
    (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 0) :
    nativeUVC3TopCoefficient L w hL hw t h M 1 Fin.elim0 α j = 0 ∧
      nativeUVC3TopPlaneCoefficient (r := 1) t w h M Fin.elim0 α j = 0 := by
  classical
  have hT (χ : Fin 0 → Bool) (β : Fin 2 → Bool × Bool) (k : Fin 2 ⊕ Fin 0) :
      nativeUVC3TopOrderedCoefficient (r := 1) L hL (nativeUVTorusPotential L w hL hw)
        t h M χ β k = 0 := by
    rw [show χ = Fin.elim0 from Subsingleton.elim _ _,
      nativeUVC3TopOrderedCoefficient_eq_liftedSelectedDensity L w hL hw hv]
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro s _
    have hz : nativeUVC3TopLiftedSelectedDensity t w L hL h M Fin.elim0 s k = 0 := by
      unfold nativeUVC3TopLiftedSelectedDensity
      have hz' (x) := firstOrderQuadratic_bandLogDensity_zero s k _
        (fun ω => (nativeBand_zero_at_origin L hL t h M hh ω).1) x
      funext x
      by_cases hx : x ∈ referencePlanar_centralConfigs L (referenceUV_bareOutputSite s k)
      · rw [Set.indicator_of_mem hx, hz', mul_zero, Pi.zero_apply]
      · rw [Set.indicator_of_notMem hx, Pi.zero_apply]
    rw [hz, withDensityᵥ_zero, VectorMeasure.map_zero]
  have hP (χ : Fin 0 → Bool) (β : Fin 2 → Bool × Bool) (k : Fin 2 ⊕ Fin 0) :
      nativeUVC3TopPlaneOrderedCoefficient (r := 1) t w h M χ β k = 0 := by
    rw [show χ = Fin.elim0 from Subsingleton.elim _ _]
    unfold nativeUVC3TopPlaneOrderedCoefficient
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro s _
    have hz : nativeUVC3TopPlaneSelectedDensity t w h M Fin.elim0 s k = 0 := by
      funext x
      simp only [nativeUVC3TopPlaneSelectedDensity,
        firstOrderQuadratic_bandLogDensity_zero s k _
          (fun ω => (nativeBand_zero_at_origin L hL t h M hh ω).2),
        mul_zero, Pi.zero_apply]
    rw [hz, withDensityᵥ_zero, VectorMeasure.map_zero]
  simp only [nativeUVC3TopCoefficient, nativeUVC3TopPlaneCoefficient,
    referenceUV_symmetrizeCoefficient, hT, hP, VectorMeasure.map_zero, smul_zero,
    Finset.sum_const_zero, and_self]

/-- The native source-free order-one wrapped defect vanishes in every
retained degree. This is the bare contribution to the finite prefix. -/
theorem nativeUVC3Top_sourceFree_firstOrder_eq_wrapped
    {f : ℕ} (w R : ℝ) (hw : 0 < w) (hR : 0 < R) (hR₁ : 1 ≤ R)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    let L := w*R
    let hL := mul_pos hw hR
    let : Fact (0 < L) := ⟨hL⟩
    nativeUVC3TopCoefficient L w hL hw t h M 1 Fin.elim0 α j =
      referenceUV_wrappedCoefficientReanchor L j
        (nativeUVC3TopPlaneCoefficient (r := 1) t w h M Fin.elim0 α j) := by
  intro L hL
  let : Fact (0 < L) := ⟨hL⟩
  let : Fact (0 < R) := ⟨hR⟩
  by_cases h₂ : f = 2
  · subst f
    obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
    have hv : Continuous (nativeUVTorusPotential L w hL hw) :=
      (nativePotential_eq_widthTorus w R hw hR) ▸ (hpot R hR hR₁).continuous
    obtain ⟨hT, hP⟩ := nativeFirstOrderQuadratic_eq_zero L w hL hw hv t h M hh α j
    change nativeUVC3TopCoefficient L w hL hw t h M 1 Fin.elim0 α j =
      referenceUV_wrappedCoefficientReanchor L j
        (nativeUVC3TopPlaneCoefficient (r := 1) t w h M Fin.elim0 α j)
    rw [hT, hP, map_zero]
  by_cases h₄ : f = 4
  · subst f
    exact nativeUVC3Top_bareQuartic_eq_wrapped w R hw hR hR₁ t h M α j
  have hf : 0 < f := by
    rcases j with i | i
    · exact (Nat.zero_le i.val).trans_lt i.isLt
    · exact Fin.elim0 i
  have : IsEmpty ↥(referenceUV_bareSelections 1 0 f) := ⟨fun s => by
    have hs := referenceUV_bareSelectedCoefficient_count L (nativeUVTorusPotential L w hL hw)
      Fin.elim0 s j
    omega⟩
  simp [nativeUVC3TopCoefficient, nativeUVC3TopPlaneCoefficient, referenceUV_symmetrizeCoefficient,
    nativeUVC3TopOrderedCoefficient, nativeUVC3TopPlaneOrderedCoefficient]

end TiltedIsing.Impl.Reference
