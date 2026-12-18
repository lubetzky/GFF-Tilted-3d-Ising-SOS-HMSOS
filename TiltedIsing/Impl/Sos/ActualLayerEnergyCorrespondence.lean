-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ActualLayerGasCorrespondence
public import TiltedIsing.Impl.Sos.StackCoverExcess
public import TiltedIsing.Impl.Interface.IsolatedPatchEnergy
public import TiltedIsing.Impl.Sos.PeriodicFiberHmsosGas
public import TiltedIsing.Impl.Tetris.Basic

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical

private theorem sosActualAxisGoodFinset_sum_excess
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hnonempty : ∀ d ∈ F, d.support.Nonempty)
    (hanti : ∀ d ∈ F, AntitoneIn 1 (axisRotatedConfig i d.configuration)) :
    (∑ a ∈ sosActualAxisGoodFinset F hnonempty hanti,
      (axisTorusDefectExcess a.1 : ℝ)) =
      ∑ d : {d // d ∈ F}, (axisTorusDefectExcess d.1 : ℝ) := by
  classical
  let f : {d // d ∈ F} → SosActualAxisDefectMember n Θ₁ Θ₂ i φ :=
    fun d => ⟨d.1, hnonempty d.1 d.2, hanti d.1 d.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hv : a.1 = b.1 := congrArg (fun x : SosActualAxisDefectMember n Θ₁ Θ₂ i φ => x.1) hab
    exact Subtype.ext hv
  change (∑ a ∈ F.attach.image f, (axisTorusDefectExcess a.1 : ℝ)) =
    ∑ d : {d // d ∈ F}, (axisTorusDefectExcess d.1 : ℝ)
  calc
    _ = ∑ d ∈ F.attach, (axisTorusDefectExcess (f d).1 : ℝ) := by
      rw [Finset.sum_image (fun _ _ _ _ hab => hf hab)]
    _ = ∑ d : {d // d ∈ F}, (axisTorusDefectExcess d.1 : ℝ) := by
      simp only [f]
      rfl

/-- The first-stage physical energy drop of a source layer is the sum of its isolated defect
excesses. This uses the exact repatching identity and keeps the original finite-cell Ising
energy (Definition 3.13 [`def:two-step-history`]; Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosOuterLayer_energyExcess_eq_defectSum
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (O : SosOuterHistoryLayer φ hφ)
    (I : SosInnerHistoryLayer O) :
    ((TiltedIsing.isingEnergy n O.intermediate : ℝ) -
      TiltedIsing.isingEnergy n φ.1) =
      ∑ a : Interface.HistoryOuterDefect (sosTwoStepHistoryAssemble O I),
        (axisTorusDefectExcess a.1 : ℝ) := by
  classical
  let F := O.outerDefects
  have hZ := Interface.combineAxisDefectFamily_energy φ F O.outerSeparated
  have hsum :
      ((TiltedIsing.isingEnergy n (combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 F
          O.outerSeparated) : ℝ) - TiltedIsing.isingEnergy n φ.1) =
        ∑ d ∈ F,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1) := by
    exact_mod_cast hZ
  have hreplace :
      ∑ d ∈ F, (axisTorusDefectExcess d : ℝ) =
        ∑ d ∈ F,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1) := by
    apply Finset.sum_congr rfl
    intro d hd
    exact axisTorusDefectExcess_eq d
  have hgood := sosActualAxisGoodFinset_sum_excess F O.outerSupportsNonempty
    (sosOuterLayer_defectAntitone O I)
  have hsource :
      (∑ a : {d // d ∈ F}, (axisTorusDefectExcess a.1 : ℝ)) =
        ∑ d ∈ F, (axisTorusDefectExcess d : ℝ) := by
    change (∑ d ∈ F.attach, (axisTorusDefectExcess d.1 : ℝ)) = _
    exact Finset.sum_attach F (fun d => (axisTorusDefectExcess d : ℝ))
  have hgood' :
      (∑ a ∈ sosOuterLayerGoodDefects O I, (axisTorusDefectExcess a.1 : ℝ)) =
        ∑ a : Interface.HistoryOuterDefect (sosTwoStepHistoryAssemble O I),
          (axisTorusDefectExcess a.1 : ℝ) := by
    calc
      _ = ∑ d ∈ F.attach, (axisTorusDefectExcess d.1 : ℝ) := by
        simpa [sosOuterLayerGoodDefects] using hgood
      _ = _ := by rfl
  rw [O.intermediateIsPatch]
  calc
    ((TiltedIsing.isingEnergy n
          (combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 F O.outerSeparated) : ℝ) -
        TiltedIsing.isingEnergy n φ.1) =
      ∑ d ∈ F,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n φ.1) := hsum
    _ = ∑ d ∈ F, (axisTorusDefectExcess d : ℝ) := hreplace.symm
    _ = ∑ a ∈ sosOuterLayerGoodDefects O I,
        (axisTorusDefectExcess a.1 : ℝ) := hsource.symm.trans hgood'.symm
    _ = ∑ a : Interface.HistoryOuterDefect (sosTwoStepHistoryAssemble O I),
        (axisTorusDefectExcess a.1 : ℝ) := hgood'

/-- The second-stage physical energy drop of a source layer is the sum of its isolated defect
excesses, by the same exact repatching identity (Definition 3.13 [`def:two-step-history`]; Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosInnerLayer_energyExcess_eq_defectSum
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (O : SosOuterHistoryLayer φ hφ)
    (I : SosInnerHistoryLayer O) :
    ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
      TiltedIsing.isingEnergy n O.intermediate) =
      ∑ a : Interface.HistoryInnerDefect (sosTwoStepHistoryAssemble O I),
        (axisTorusDefectExcess a.1 : ℝ) := by
  classical
  let F := I.innerDefects
  have hZ := Interface.combineAxisDefectFamily_energy
    (⟨O.intermediate, Classical.choose O.intermediatePeriodic,
      Classical.choose_spec O.intermediatePeriodic⟩ : PeriodicTorusSurface n Θ₁ Θ₂)
    F I.innerSeparated
  have hsum :
      ((TiltedIsing.isingEnergy n (combineAxisDefectFamily n Θ₁ Θ₂ 1 O.intermediate
          F I.innerSeparated) : ℝ) - TiltedIsing.isingEnergy n O.intermediate) =
        ∑ d ∈ F,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n O.intermediate) := by
    exact_mod_cast hZ
  have hreplace :
      ∑ d ∈ F, (axisTorusDefectExcess d : ℝ) =
        ∑ d ∈ F,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n O.intermediate) := by
    apply Finset.sum_congr rfl
    intro d hd
    exact axisTorusDefectExcess_eq d
  have hgood := sosActualAxisGoodFinset_sum_excess F I.innerSupportsNonempty
    (sosInnerLayer_defectAntitone O I)
  have hsource :
      (∑ a : {d // d ∈ F}, (axisTorusDefectExcess a.1 : ℝ)) =
        ∑ d ∈ F, (axisTorusDefectExcess d : ℝ) := by
    change (∑ d ∈ F.attach, (axisTorusDefectExcess d.1 : ℝ)) = _
    exact Finset.sum_attach F (fun d => (axisTorusDefectExcess d : ℝ))
  have hgood' :
      (∑ a ∈ sosInnerLayerGoodDefects O I, (axisTorusDefectExcess a.1 : ℝ)) =
        ∑ a : Interface.HistoryInnerDefect (sosTwoStepHistoryAssemble O I),
          (axisTorusDefectExcess a.1 : ℝ) := by
    calc
      _ = ∑ d ∈ F.attach, (axisTorusDefectExcess d.1 : ℝ) := by
        simpa [sosInnerLayerGoodDefects] using hgood
      _ = _ := by rfl
  rw [I.finalIsPatch]
  calc
    ((TiltedIsing.isingEnergy n
          (combineAxisDefectFamily n Θ₁ Θ₂ 1 O.intermediate F I.innerSeparated) : ℝ) -
        TiltedIsing.isingEnergy n O.intermediate) =
      ∑ d ∈ F,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n O.intermediate) := hsum
    _ = ∑ d ∈ F, (axisTorusDefectExcess d : ℝ) := hreplace.symm
    _ = ∑ a ∈ sosInnerLayerGoodDefects O I,
        (axisTorusDefectExcess a.1 : ℝ) := hsource.symm.trans hgood'.symm
    _ = ∑ a : Interface.HistoryInnerDefect (sosTwoStepHistoryAssemble O I),
        (axisTorusDefectExcess a.1 : ℝ) := hgood'

/-- The source outer-layer Boltzmann weight becomes the quotient-family activity product under
the actual-to-quotient family equivalence (Definition 3.13 [`def:two-step-history`]; Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosOuterLayer_weight_eq_quotientFamilyProduct
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (O : SosOuterHistoryLayer φ hφ)
    (I : SosInnerHistoryLayer O) (t : ℝ) :
    ENNReal.ofReal (Real.exp (-t *
        ((TiltedIsing.isingEnergy n O.intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1))) =
      ∏ c ∈ (sosOuterLayerQuotientFamilyEquiv O I
        ⟨sosOuterLayerGoodDefects O I, sosOuterLayerGoodDefects_separated O I⟩).1,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
          (sosOuterLayerQuotientHeight φ) c.state) := by
  classical
  let F := sosOuterLayerGoodDefects O I
  have hsum := sosOuterLayer_energyExcess_eq_defectSum O I
  have hgood :
      (∑ a ∈ F, (axisTorusDefectExcess a.1 : ℝ)) =
        ∑ a : Interface.HistoryOuterDefect (sosTwoStepHistoryAssemble O I),
          (axisTorusDefectExcess a.1 : ℝ) := by
    calc
      _ = ∑ d ∈ O.outerDefects.attach, (axisTorusDefectExcess d.1 : ℝ) := by
        simpa [F, sosOuterLayerGoodDefects] using
          sosActualAxisGoodFinset_sum_excess O.outerDefects O.outerSupportsNonempty
            (sosOuterLayer_defectAntitone O I)
      _ = _ := by rfl
  have harg : -t *
      ((TiltedIsing.isingEnergy n O.intermediate : ℝ) -
        TiltedIsing.isingEnergy n φ.1) =
      ∑ a ∈ F, (-t * (axisTorusDefectExcess a.1 : ℝ)) := by
    rw [hsum, ← hgood]
    simp [Finset.mul_sum]
  have hprod :
      ENNReal.ofReal (Real.exp (-t *
          ((TiltedIsing.isingEnergy n O.intermediate : ℝ) -
            TiltedIsing.isingEnergy n φ.1))) =
        ∏ a ∈ F, ENNReal.ofReal
          (Real.exp (-t * (axisTorusDefectExcess a.1 : ℝ))) := by
    rw [harg, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
      (fun _ _ => (Real.exp_pos _).le)]
  calc
    _ = ∏ a ∈ F, ENNReal.ofReal
        (Real.exp (-t * (axisTorusDefectExcess a.1 : ℝ))) := hprod
    _ = _ := sosOuterLayerQuotientFamily_productWeight O I
      ⟨F, sosOuterLayerGoodDefects_separated O I⟩ t

/-- The source inner-layer Boltzmann weight becomes the quotient-family activity product under
the actual-to-quotient family equivalence (Definition 3.13 [`def:two-step-history`]; Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosInnerLayer_weight_eq_quotientFamilyProduct
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (O : SosOuterHistoryLayer φ hφ)
    (I : SosInnerHistoryLayer O) (t : ℝ) :
    ENNReal.ofReal (Real.exp (-t *
        ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
          TiltedIsing.isingEnergy n O.intermediate))) =
      ∏ c ∈ (sosInnerLayerQuotientFamilyEquiv O I
        ⟨sosInnerLayerGoodDefects O I, sosInnerLayerGoodDefects_separated O I⟩).1,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
          (sosInnerLayerQuotientHeight O) c.state) := by
  classical
  let F := sosInnerLayerGoodDefects O I
  have hsum := sosInnerLayer_energyExcess_eq_defectSum O I
  have hgood :
      (∑ a ∈ F, (axisTorusDefectExcess a.1 : ℝ)) =
        ∑ a : Interface.HistoryInnerDefect (sosTwoStepHistoryAssemble O I),
          (axisTorusDefectExcess a.1 : ℝ) := by
    calc
      _ = ∑ d ∈ I.innerDefects.attach, (axisTorusDefectExcess d.1 : ℝ) := by
        simpa [F, sosInnerLayerGoodDefects] using
          sosActualAxisGoodFinset_sum_excess I.innerDefects I.innerSupportsNonempty
            (sosInnerLayer_defectAntitone O I)
      _ = _ := by rfl
  have harg : -t *
      ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
        TiltedIsing.isingEnergy n O.intermediate) =
      ∑ a ∈ F, (-t * (axisTorusDefectExcess a.1 : ℝ)) := by
    rw [hsum, ← hgood]
    simp [Finset.mul_sum]
  have hprod :
      ENNReal.ofReal (Real.exp (-t *
          ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
            TiltedIsing.isingEnergy n O.intermediate))) =
        ∏ a ∈ F, ENNReal.ofReal
          (Real.exp (-t * (axisTorusDefectExcess a.1 : ℝ))) := by
    rw [harg, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
      (fun _ _ => (Real.exp_pos _).le)]
  calc
    _ = ∏ a ∈ F, ENNReal.ofReal
        (Real.exp (-t * (axisTorusDefectExcess a.1 : ℝ))) := hprod
    _ = _ := sosInnerLayerQuotientFamily_productWeight O I
      ⟨F, sosInnerLayerGoodDefects_separated O I⟩ t

end TiltedIsing.Impl.Sos

end
