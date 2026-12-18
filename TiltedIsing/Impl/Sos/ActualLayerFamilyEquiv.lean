-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ActualLayerDefectEquiv

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

/-- An actual defect together with the nonempty-support and transverse-monotonicity conditions
needed by the one-defect source carrier (Definition 3.13 [`def:two-step-history`]). -/
abbrev SosActualAxisDefectMember (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (φ : Cube → Bool) :=
  {d : AxisTorusDefect n Θ₁ Θ₂ i φ //
    d.support.Nonempty ∧ AntitoneIn 1 (axisRotatedConfig i d.configuration)}

/-- Separation for an unordered finite family of actual source defects. -/
def sosActualAxisFamilySeparated {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (SosActualAxisDefectMember n Θ₁ Θ₂ i φ)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
    ∀ q ∈ a.1.support, ∀ r ∈ b.1.support,
      ¬ (q = r ∨ AxisQuotientSqStarAdj i q r)

/-- Separation for an unordered finite family of quotient defects on one fixed reference height.
-/
def sosQuotientAxisFamilySeparated {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)}
    (F : Finset (SosAxisQuotientDefectCode i h)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
    ∀ q ∈ quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h a.state,
      ∀ r ∈ quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h b.state,
        ¬ quotientSqStarAdj (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) q r

theorem axisAdj_to_quotientAdj {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {q r : AxisSquareTorus n Θ₁ Θ₂ i}
    (hqr : q = r ∨ AxisQuotientSqStarAdj i q r) :
    quotientSqStarAdj (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) q)
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) r) := by
  cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
  rcases hqr with heq | hAdj
  · exact Or.inl heq
  · rcases hAdj with ⟨x, y, hx, hy, hxy⟩
    exact Or.inr ⟨x, y, hx, hy, hxy⟩

theorem quotientAdj_to_axisAdj {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {q r : TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)}
    (hqr : quotientSqStarAdj (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) q r) :
    (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm q) =
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm r) ∨
      AxisQuotientSqStarAdj i
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm q)
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm r) := by
  cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
  exact hqr

/-- The support transport commutes with the one-defect equivalence. -/
theorem sosAxisQuotientDefectEquiv_support
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (hi : i = 0 ∨ i = 1)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (href : axisRotatedConfig i φ = sosSpin h.1)
    (hheight : ∀ d : AxisTorusDefect n Θ₁ Θ₂ i φ, axisQuotientHeight d = h.1)
    (d : SosActualAxisDefectMember n Θ₁ Θ₂ i φ) :
    quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h
      ((sosAxisQuotientDefectEquiv hi h href hheight) d).state =
        axisDefectSupportQuotient d.1 := by
  change quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h
    (axisDefectToSosQuotientCode d.1 h (hheight d.1) d.2.1 d.2.2).state = _
  exact axisDefectToSosQuotientCode_support d.1 h (hheight d.1) d.2.1 d.2.2

/-- The one-defect equivalence lifts to unordered finite families and preserves exactly the
source pairwise-separation condition (Definition 3.13 [`def:two-step-history`]; Lemma 3.15 [`lem:sos-inner-gas`]). -/
noncomputable def sosAxisDefectFamilyEquiv
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (hi : i = 0 ∨ i = 1)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (href : axisRotatedConfig i φ = sosSpin h.1)
    (hheight : ∀ d : AxisTorusDefect n Θ₁ Θ₂ i φ, axisQuotientHeight d = h.1) :
    {F : Finset (SosActualAxisDefectMember n Θ₁ Θ₂ i φ) //
      sosActualAxisFamilySeparated F} ≃
      {F : Finset (SosAxisQuotientDefectCode i h) // sosQuotientAxisFamilySeparated F} where
  toFun F := by
    classical
    let e := sosAxisQuotientDefectEquiv hi h href hheight
    refine ⟨F.1.map e.toEmbedding, ?_⟩
    intro a ha b hb hab q hq r hr hqr
    rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
    have hne : a₀ ≠ b₀ := by
      intro heq
      exact hab (congrArg e heq)
    have hsA := sosAxisQuotientDefectEquiv_support hi h href hheight a₀
    have hsB := sosAxisQuotientDefectEquiv_support hi h href hheight b₀
    have hq' : q ∈ axisDefectSupportQuotient a₀.1 := by
      rw [← hsA]
      exact hq
    have hr' : r ∈ axisDefectSupportQuotient b₀.1 := by
      rw [← hsB]
      exact hr
    have hqActual : (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm q) ∈
        a₀.1.support := by
      change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm q) ∈
        a₀.1.support at hq'
      exact hq'
    have hrActual : (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm r) ∈
        b₀.1.support := by
      change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm r) ∈
        b₀.1.support at hr'
      exact hr'
    exact F.2 a₀ ha₀ b₀ hb₀ hne
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm q) hqActual
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm r) hrActual
      (quotientAdj_to_axisAdj hqr)
  invFun F := by
    classical
    let e := sosAxisQuotientDefectEquiv hi h href hheight
    refine ⟨F.1.map e.symm.toEmbedding, ?_⟩
    intro a ha b hb hab q hq r hr hqr
    rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, hₐ⟩
    rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, hᵦ⟩
    subst a
    subst b
    have hne : a₀ ≠ b₀ := by
      intro heq
      apply hab
      exact congrArg e.symm heq
    have hsA := sosAxisQuotientDefectEquiv_support hi h href hheight (e.symm a₀)
    have hsB := sosAxisQuotientDefectEquiv_support hi h href hheight (e.symm b₀)
    have hsA' : quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h
        a₀.state = axisDefectSupportQuotient (e.symm a₀).1 := by
      have hstate : ((sosAxisQuotientDefectEquiv hi h href hheight) (e.symm a₀)).state =
          a₀.state := congrArg (fun c : SosAxisQuotientDefectCode i h => c.state)
            (e.apply_symm_apply a₀)
      rw [hstate] at hsA
      exact hsA
    have hsB' : quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h
        b₀.state = axisDefectSupportQuotient (e.symm b₀).1 := by
      have hstate : ((sosAxisQuotientDefectEquiv hi h href hheight) (e.symm b₀)).state =
          b₀.state := congrArg (fun c : SosAxisQuotientDefectCode i h => c.state)
            (e.apply_symm_apply b₀)
      rw [hstate] at hsB
      exact hsB
    have hqCode : (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) q) ∈
        quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h a₀.state := by
      have hq' : (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) q) ∈
          axisDefectSupportQuotient (e.symm a₀).1 := by
        change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
          (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) q)) ∈
            (e.symm a₀).1.support
        cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
        exact hq
      rw [← hsA'] at hq'
      exact hq'
    have hrCode : (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) r) ∈
        quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h b₀.state := by
      have hr' : (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) r) ∈
          axisDefectSupportQuotient (e.symm b₀).1 := by
        change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
          (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) r)) ∈
            (e.symm b₀).1.support
        cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
        exact hr
      rw [← hsB'] at hr'
      exact hr'
    have hAxisAdj := axisAdj_to_quotientAdj hqr
    exact F.2 a₀ ha₀ b₀ hb₀ hne _ hqCode _ hrCode hAxisAdj
  left_inv F := by
    apply Subtype.ext
    simp [Finset.map_map]
  right_inv F := by
    apply Subtype.ext
    simp [Finset.map_map]

/-- Package each member of an actual source finset with its nonempty-support and monotonicity
proofs, without changing the unordered family. -/
noncomputable def sosActualAxisGoodFinset {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hnonempty : ∀ d ∈ F, d.support.Nonempty)
    (hanti : ∀ d ∈ F, AntitoneIn 1 (axisRotatedConfig i d.configuration)) :
    Finset (SosActualAxisDefectMember n Θ₁ Θ₂ i φ) := by
  classical
  exact F.attach.image fun d => ⟨d.1, hnonempty d.1 d.2, hanti d.1 d.2⟩

/-- Source separation transfers to the proof-carrying version of the same actual family. -/
theorem sosActualAxisGoodFinset_separated {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hnonempty : ∀ d ∈ F, d.support.Nonempty)
    (hanti : ∀ d ∈ F, AntitoneIn 1 (axisRotatedConfig i d.configuration))
    (hF : AxisDefectFamilySeparated F) :
    sosActualAxisFamilySeparated (sosActualAxisGoodFinset F hnonempty hanti) := by
  classical
  intro a ha b hb hab q hq r hr hqr
  rcases Finset.mem_image.mp ha with ⟨da, hda, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨db, hdb, rfl⟩
  have hne : da.1 ≠ db.1 := by
    intro hEq
    apply hab
    exact Subtype.ext hEq
  exact hF da.1 da.2 db.1 db.2 hne q hq r hr hqr

private theorem graph_antitoneIn2_layer (σ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) : AntitoneIn 2 σ := by
  intro c
  have hnext := hσ (c.1, c.2.1) (c.2.2 + 1)
  have hcurr := hσ (c.1, c.2.1) c.2.2
  change σ (c.1, c.2.1, c.2.2 + 1) =
    decide (c.2.2 + 1 < TiltedIsing.columnHeight σ (c.1, c.2.1)) at hnext
  change σ (c.1, c.2.1, c.2.2) =
    decide (c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1)) at hcurr
  change σ (c.1, c.2.1, c.2.2 + 1) ≤ σ c
  rw [hnext, hcurr]
  by_cases hz : c.2.2 + 1 < TiltedIsing.columnHeight σ (c.1, c.2.1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := by omega
    simp [hz, hz']
  · simp [hz]

private theorem axisRotatedConfig0_antitoneIn1_of_antitoneIn2_layer (σ : Cube → Bool)
    (hσ : AntitoneIn 2 σ) : AntitoneIn 1 (axisRotatedConfig 0 σ) := by
  intro c
  have h := hσ (axisUnrotateCube 0 c)
  simpa [AntitoneIn, axisRotatedConfig, axisUnrotateCube, stepCube,
    setCubeCoord, cubeCoord] using h

private theorem axisRotatedConfig1_antitoneIn1_of_antitoneIn2_layer (σ : Cube → Bool)
    (hσ : AntitoneIn 2 σ) : AntitoneIn 1 (axisRotatedConfig 1 σ) := by
  intro c
  have h := hσ (axisUnrotateCube 1 c)
  simpa [AntitoneIn, axisRotatedConfig, axisUnrotateCube, stepCube,
    setCubeCoord, cubeCoord] using h

/-- The actual outer defects in a source layer, with exactly the monotonicity needed by the
axis-zero quotient code (Definition 3.13 [`def:two-step-history`]). -/
theorem sosOuterLayer_defectAntitone {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O)
    (d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1) (hd : d ∈ O.outerDefects) :
    AntitoneIn 1 (axisRotatedConfig 0 d.configuration) := by
  let hsrc := sosTwoStepHistoryAssemble O I
  have hadm := twoStepHistory_perDefectAdmissible hsrc
  exact axisRotatedConfig0_antitoneIn1_of_antitoneIn2_layer _
    (graph_antitoneIn2_layer d.configuration (hadm.1 d hd).1)

theorem sosInnerLayer_defectAntitone {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O)
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 O.intermediate) (hd : d ∈ I.innerDefects) :
    AntitoneIn 1 (axisRotatedConfig 1 d.configuration) := by
  let hsrc := sosTwoStepHistoryAssemble O I
  have hadm := twoStepHistory_perDefectAdmissible hsrc
  exact axisRotatedConfig1_antitoneIn1_of_antitoneIn2_layer _ (hadm.2 d hd)

noncomputable def sosOuterLayerGoodDefects {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
    Finset (SosActualAxisDefectMember n Θ₁ Θ₂ 0 φ.1) := by
  classical
  exact sosActualAxisGoodFinset O.outerDefects O.outerSupportsNonempty
    (sosOuterLayer_defectAntitone O I)

/-- The actual inner defects in a source layer, with the transverse monotonicity required by the
axis-one quotient code (Definition 3.13 [`def:two-step-history`]). -/
noncomputable def sosInnerLayerGoodDefects {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
    Finset (SosActualAxisDefectMember n Θ₁ Θ₂ 1 O.intermediate) := by
  classical
  exact sosActualAxisGoodFinset I.innerDefects I.innerSupportsNonempty
    (sosInnerLayer_defectAntitone O I)

theorem sosOuterLayerGoodDefects_separated {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
    sosActualAxisFamilySeparated (sosOuterLayerGoodDefects O I) := by
  change sosActualAxisFamilySeparated
    (sosActualAxisGoodFinset O.outerDefects O.outerSupportsNonempty
      (sosOuterLayer_defectAntitone O I))
  exact sosActualAxisGoodFinset_separated O.outerDefects O.outerSupportsNonempty
    (sosOuterLayer_defectAntitone O I) O.outerSeparated

theorem sosInnerLayerGoodDefects_separated {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
    sosActualAxisFamilySeparated (sosInnerLayerGoodDefects O I) := by
  change sosActualAxisFamilySeparated
    (sosActualAxisGoodFinset I.innerDefects I.innerSupportsNonempty
      (sosInnerLayer_defectAntitone O I))
  exact sosActualAxisGoodFinset_separated I.innerDefects I.innerSupportsNonempty
    (sosInnerLayer_defectAntitone O I) I.innerSeparated

/-- A source outer layer gives a compatible unordered family of quotient preimages. The exact
family equivalence is `sosAxisDefectFamilyEquiv`; `hfamily` supplies the layer's inherited
separation proof. -/
theorem sosOuterLayer_quotientFamilySeparated {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O)
    (hi : (0 : Fin 3) = 0 ∨ (0 : Fin 3) = 1)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0))
    (href : axisRotatedConfig 0 φ.1 = sosSpin h.1)
    (hheight : ∀ d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1, axisQuotientHeight d = h.1) :
    sosQuotientAxisFamilySeparated
      ((sosAxisDefectFamilyEquiv hi h href hheight)
        ⟨sosOuterLayerGoodDefects O I, sosOuterLayerGoodDefects_separated O I⟩).1 := by
  exact (sosAxisDefectFamilyEquiv hi h href hheight
    ⟨sosOuterLayerGoodDefects O I, sosOuterLayerGoodDefects_separated O I⟩).2

/-- A source inner layer gives a compatible unordered family of quotient preimages. -/
theorem sosInnerLayer_quotientFamilySeparated {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O)
    (hi : (1 : Fin 3) = 0 ∨ (1 : Fin 3) = 1)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1))
    (href : axisRotatedConfig 1 O.intermediate = sosSpin h.1)
    (hheight : ∀ d : AxisTorusDefect n Θ₁ Θ₂ 1 O.intermediate, axisQuotientHeight d = h.1) :
    sosQuotientAxisFamilySeparated
      ((sosAxisDefectFamilyEquiv hi h href hheight)
        ⟨sosInnerLayerGoodDefects O I, sosInnerLayerGoodDefects_separated O I⟩).1 := by
  exact (sosAxisDefectFamilyEquiv hi h href hheight
    ⟨sosInnerLayerGoodDefects O I, sosInnerLayerGoodDefects_separated O I⟩).2

end TiltedIsing.Impl.Sos

end
