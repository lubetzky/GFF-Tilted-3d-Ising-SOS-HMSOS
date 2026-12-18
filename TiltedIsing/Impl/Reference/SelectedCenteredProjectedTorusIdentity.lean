-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusBudget
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedRetainedSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedBudget
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import Mathlib.Tactic

/-! # Signed Wick identification for the retained native words -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem retainedGenerator_coord_eq_one (n : ℕ) :
    (monomialBasis n).coord (Finset.univ.image (@nativeCenteredRetainedGenerator n))
      (ExteriorAlgebra.ιMulti ℂ n (fun l => Pi.single (nativeCenteredRetainedGenerator l) 1)) = 1 := by
  classical
  let e : Fin n ↪ Fin (2*n) := ⟨nativeCenteredRetainedGenerator,
    fun _ _ h => Fin.ext (congrArg (fun v : Fin (2*n) => v.val) h)⟩
  let u := Finset.univ.map e
  have hu : u.card = n := by simp [u]
  have hu' : u = Finset.univ.image (@nativeCenteredRetainedGenerator n) := Finset.map_eq_image e _
  rw [← hu']
  have he : (u.orderEmbOfFin hu : Fin n → Fin (2*n)) = nativeCenteredRetainedGenerator := by
    symm
    apply Finset.orderEmbOfFin_unique hu
    · intro i
      exact Finset.mem_map_of_mem e (Finset.mem_univ i)
    · exact fun _ _ h => h
  have hw : monomialBasis n u = ExteriorAlgebra.ιMulti ℂ n
      (fun l => Pi.single (nativeCenteredRetainedGenerator l) 1) := by
    change (Pi.basisFun ℂ (Fin (2*n))).ExteriorAlgebra u = _
    rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2*n))) hu,
      ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    change ExteriorAlgebra.ιMulti ℂ n (fun l => Pi.basisFun ℂ _ (u.orderEmbOfFin hu l)) = _
    simp only [he, Pi.basisFun_apply]
  rw [← hw, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

private theorem retainedSlot_eq_of_label
    {b t : ℕ} {f : Fin b → ℕ} {k : ∀ i, Fin (f i) → Option (Fin t)}
    (hk : referenceUV_hasUniquePlacementLabels k) {l : Fin t}
    {z w : JetKernelOneStepInputSlots f}
    (hz : k z.1 z.2 = some l) (hw : k w.1 w.2 = some l) : z = w := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (hk l)
  have hm (z : JetKernelOneStepInputSlots f) (h : k z.1 z.2 = some l) :
      z ∈ Finset.univ.filter (fun z : JetKernelOneStepInputSlots f => k z.1 z.2 = some l) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have h₁ := hm z hz
  have h₂ := hm w hw
  rw [hv, Finset.mem_singleton] at h₁ h₂
  exact h₁.trans h₂.symm

/-- Labelling the retained subset leaves each original block in its original order. -/
theorem retainedPlaced_word_eq_subset
    {b t : ℕ} {f : Fin b → ℕ} (c L T : ℝ) (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (S : ∀ i, Finset (Fin (f i)))
    (k : ∀ i, Fin (f i) → Option (Fin t))
    (hk : referenceUV_hasUniquePlacementLabels k) (hS : referenceUV_placedSlots k = S)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin b) :
    let V (z : JetKernelOneStepInputSlots f) :=
      phiGen (packet7C3RetainedPositionProbe c L T a (β z.1 z.2) (y z.1 (.inl z.2)))
    let pick (l : Fin t) : JetKernelOneStepInputSlots f :=
      let z := referenceUV_placedSlotEquiv k hk l
      ⟨z.1, z.2.val⟩
    nativeCenteredPlacedWord c L T a β k (V ∘ pick) i (y i) = ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => if l ∈ S i then (0, V ⟨i,l⟩) else
        (nativeCenteredFastProbe c L T a (β i l) (y i (.inl l)), 0)) := by
  classical
  intro V pick
  unfold nativeCenteredPlacedWord
  congr 1
  funext l
  have hs : l ∈ S i ↔ (k i l).isSome = true := by
    rw [← hS]
    simp [referenceUV_placedSlots]
  cases h : k i l with
  | none => simp [h, hs]
  | some p =>
    have hp : k (pick p).1 (pick p).2 = some p :=
      referenceUV_placedSlotEquiv_apply k hk p
    have he : pick p = ⟨i,l⟩ := retainedSlot_eq_of_label hk hp h
    simp only [Option.elim_some, ite_eq_left (hs.mpr (by simp [h])), Function.comp_apply, he]

private theorem signedHistories_eq_unitDensities
    {r q n d : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (M : Matrix (Fin q) (Fin q) ℂ) (E : Fin n → GeneratorSpace d) :
    (∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        A.blackVertex A.whiteVertex,
        (((A.wickSign * (contractionHistorySign H : ℂ)) * contractionCovarianceProduct M H *
          ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S A.blackVertex A.whiteVertex M p H).det) •
          ExteriorAlgebra.ιMulti ℂ n E)) =
      (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        referenceUV_markedDensity A id id (fun l => Pi.single (nativeCenteredRetainedGenerator l) 1)
          M (Finset.univ.image (@nativeCenteredRetainedGenerator n)) H.1.val H.2.val) •
          ExteriorAlgebra.ιMulti ℂ n E := by
  classical
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul,
    retainedGenerator_coord_eq_one, mul_one]
  rw [Finset.sum_smul, Fintype.sum_sigma]
  apply (Finset.sum_coe_sort _ _).symm.trans
  apply Finset.sum_congr rfl
  intro H _
  exact (Finset.sum_coe_sort _ _).symm

/-- For a balanced retained subset, the native cumulant is the sum of
signed Wick densities with the ordered wedge of the surviving probes.
A coordinate of the ordered unit wedge has coefficient one. -/
theorem nativeCenteredRetainedSubset_eq_wickDensities
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {r t : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (S : ∀ i, Finset (Fin (f i)))
    (k : ∀ i, Fin (f i) → Option (Fin t))
    (hk : referenceUV_hasUniquePlacementLabels k) (hS : referenceUV_placedSlots k = S)
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let R := referenceUV_torusPlacedRole β k
    let q := firstTreeRoleCount R .fastBlack
    let n := firstTreeRoleCount R .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum R hb)
    let pick := centeredProjectedWickSlot β k hb
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let V (i : Fin (r+1)) (l : Fin (f i)) :=
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    let pos (z : JetKernelOneStepInputSlots f) := y z.1 (.inl z.2)
    let black (l : Fin q) := pick (.inl l)
    let white (l : Fin q) := pick (.inr (.inl l))
    let out (l : Fin n) := pick (.inr (.inr l))
    let M : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun p q => ∑ l,
      packet7C3RetainedPositionProbe c L T a ((β (black p).1 (black p).2).1,true)
        (pos (black p)) (phiIdx l false) * nativeReceivingCovariance D g L j l *
      packet7C3RetainedPositionProbe c L T a ((β (white q).1 (white q).2).1,false)
        (pos (white q)) (phiIdx l true)
    let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
    gaussianCovarianceJointCumulant C (fun i => ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => if l ∈ S i then (0, phiGen (V i l)) else
        (nativeCenteredFastProbe c L T a (β i l) (y i (.inl l)), 0))) =
      (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        referenceUV_markedDensity A id id e M u H.1.val H.2.val) •
          ExteriorAlgebra.ιMulti ℂ n (fun l => phiGen (V (out l).1 (out l).2)) := by
  classical
  intro R q n A pick c T a C V pos black white out M e u
  let E := nativeCenteredExternalLabels β k hk
  let Y (p : Fin t) : JetKernelOneStepInputSlots f :=
    let z := referenceUV_placedSlotEquiv k hk p
    ⟨z.1,z.2.val⟩
  let X (z : JetKernelOneStepInputSlots f) := phiGen (V z.1 z.2)
  let F := X ∘ Y
  have hOut (l : Fin n) : k (out l).1 (out l).2 = some (E l) :=
    nativeCenteredExternalLabels_apply β k hk hb l
  have hY (l : Fin n) : Y (E l) = out l := by
    exact retainedSlot_eq_of_label hk (referenceUV_placedSlotEquiv_apply k hk (E l)) (hOut l)
  have hWord := fun i => retainedPlaced_word_eq_subset c L T a β S k hk hS y i
  have hHist := nativeCenteredPlacedCumulant_eq_histories D g 1 L j 0 0 β k F hf hb y
  simp only [zero_mul, add_zero, mul_one] at hHist
  change gaussianCovarianceJointCumulant C (fun i =>
    nativeCenteredPlacedWord c L T a β k F i (y i)) = _ at hHist
  have hw := congrArg (gaussianCovarianceJointCumulant C) (funext hWord)
  rw [← hw, hHist]
  have hExt (l : Fin n) : (k (out l).1 (out l).2).elim 0 F = X (out l) := by
    simp only [hOut, Option.elim_some, F, Function.comp_apply, hY]
  exact (signedHistories_eq_unitDensities A M _).trans
    (congrArg (fun E : Fin n → GeneratorSpace (irDim c L) =>
      (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        referenceUV_markedDensity A id id e M u H.1.val H.2.val) •
        ExteriorAlgebra.ιMulti ℂ n E) (funext hExt))

end TiltedIsing.Impl.Reference.Packet7R1
