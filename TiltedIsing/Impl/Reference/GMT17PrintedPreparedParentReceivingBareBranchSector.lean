-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFibreAddresses
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareSector
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import Mathlib.Tactic

/-! # Finite degree sectors of the shell-zero branching fibres -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

/-- Fix the original complete contour degrees and the number of retained legs.
The selection and colour mask of every surviving branch address are retained. -/
abbrev PrintedPreparedBareBranchSector {r : ℕ}
    (children : Fin r → BareEndpoint) (d : ℕ) :=
  {A : JetKernelOneStepColorDatum r //
    A.degree = (fun i => 2 * (children i).degree) ∧ A.external = 2 * d + 2}

noncomputable def printedPreparedBareBranchSectorFintype {r : ℕ} (hr : 0 < r)
    (children : Fin r → BareEndpoint) (d : ℕ) :
    Fintype (PrintedPreparedBareBranchSector children d) := by
  let f := fun i : Fin r => 2 * (children i).degree
  let I := Σ e : {e // e ∈ jetKernelOneStepRetainedBox f},
    Σ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
      JetKernelOneStepColorFiber f e.val S
  let E := jetKernelOneStepCanonicalEquiv hr
  let F (x : I) : JetKernelOneStepColorDatum r := E.symm ⟨f, x⟩
  let J := {x : I // (F x).external = 2 * d + 2}
  let G (x : J) : PrintedPreparedBareBranchSector children d :=
    ⟨F x.val, rfl, x.property⟩
  apply Fintype.ofSurjective G
  rintro ⟨A, hA, hN⟩
  generalize hx : E A = y
  rcases y with ⟨degree, x⟩
  have he : degree = f := (congrArg Sigma.fst hx).symm.trans hA
  subst degree
  have hF : F x = A := (congrArg E.symm hx).symm.trans (E.symm_apply_apply A)
  exact ⟨⟨x, congrArg JetKernelOneStepColorDatum.external hF |>.trans hN⟩, Subtype.ext hF⟩

private theorem bareBranch_value_zero_off_sector
    {r : ℕ} (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ)
    (children : Fin r → BareEndpoint) (d : ℕ) (A : JetKernelOneStepColorDatum r)
    (hA : ¬ (A.degree = (fun i => 2 * (children i).degree) ∧ A.external = 2 * d + 2)) :
    (JetKernel.oneStepColorContraction g r A
      (fun i => printedPreparedBareTerm a (children i))).value (2 * d + 2) = 0 := by
  let K := fun i => printedPreparedBareTerm a (children i)
  by_cases he : A.external = 2 * d + 2
  swap
  · funext α x
    change (JetKernel.oneStepColorContraction g r A K).value (2 * d + 2) α x = 0
    unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
    simp only [JetKernel.oneStepSector]
    exact dite_eq_right (Ne.symm he)
  have hdeg : A.degree ≠ (fun i => 2 * (children i).degree) :=
    fun h => hA ⟨h, he⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hdeg
  have hlength : (A.family.words i).length ≠ 2 * ((children i).degree + 1) := by
    rw [A.length]
    omega
  have hprod (v) : jetKernelOneStepInputProduct A.family
      (jetKernelOneStepMaskedInput A.family A.mask K) v = 0 := by
    unfold jetKernelOneStepInputProduct
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold jetKernelOneStepMaskedInput
    split
    · exact bareEndpoint_value_zero_of_ne_degree a (children i) _ hlength _ _
    · rfl
  have hv (α : Fin A.external → JetLeg) (x : Fin A.external → Position) :
      (JetKernel.oneStepColorContraction g r A K).value A.external α x = 0 := by
    rw [JetKernel.oneStepColorContraction_value]
    simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hprod]
  funext α x
  change (JetKernel.oneStepColorContraction g r A K).value (2 * d + 2) α x = 0
  revert α x
  rw [← he]
  exact hv

/-- On a fixed shell-zero branching tree the full raw packet sum is the
finite sum over the original canonical addresses with the tested degrees.
The ordered tuple of children and the branching normalization are unchanged. -/
theorem printedPreparedTopBranchFibre_hasSum_sector
    (D : InfraredShellData) (a : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
    (d : ℕ) (q : Probe 1 (2 * (d + 1))) :
    let O := printedPreparedTopOutput D a
    let τ : ShellTree 0 := ⟨k + 1, children⟩
    let φ := preparedParentCellProbe D q
    letI := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children d
    HasSum (fun i : {i : O.Ix // printedPreparedTopTree D a i = τ} =>
      (O.term i.val).lowForm (2 * d) φ)
      (∑ A : PrintedPreparedBareBranchSector children d,
        (O.term (.inr (.inr ⟨k, A.val, children⟩))).lowForm (2 * d) φ) := by
  intro O τ φ
  letI := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children d
  let F (i : {i : O.Ix // printedPreparedTopTree D a i = τ}) := (O.term i.val).lowForm (2 * d) φ
  let f (A : PrintedPreparedBareBranchSector children d) :
      {i : O.Ix // printedPreparedTopTree D a i = τ} :=
    ⟨.inr (.inr ⟨k, A.val, children⟩), rfl⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    have h' := Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))
    have hpair : (i.val, children) = (j.val, children) := Sigma.mk.inj_iff.mp h' |>.2.eq
    exact congrArg Prod.fst hpair
  have hz (i : {i : O.Ix // printedPreparedTopTree D a i = τ})
      (hi : i ∉ Set.range f) : F i = 0 := by
    rcases i with ⟨e | ⟨A, e⟩ | ⟨l, A, es⟩, h⟩
    · have he : 0 = k + 1 := congrArg Sigma.fst h
      omega
    · have he : 0 = k + 1 := congrArg Sigma.fst h
      omega
    · have hl : l + 1 = k + 1 := congrArg Sigma.fst h
      have hl' : l = k := by omega
      subst l
      have hc : es = children := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      subst es
      have hA : ¬ (A.degree = (fun i => 2 * (children i).degree) ∧ A.external = 2 * d + 2) :=
        fun h => hi ⟨⟨A, h⟩, rfl⟩
      let g := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
      let K := JetKernel.oneStepColorContraction g (k + 2) A
        (fun i => printedPreparedBareTerm a (children i))
      change (K.smul ((k + 2).factorial : ℂ)⁻¹).lowForm (2 * d) φ = 0
      have hv : K.value (2 * d + 2) = 0 := bareBranch_value_zero_off_sector g a children d A hA
      rw [JetKernel.lowForm_smul]
      simp only [JetKernel.lowForm, hv, Pi.zero_apply, zero_mul, tsum_zero,
        Finset.sum_const_zero, mul_zero]
  exact (hf.hasSum_iff hz).mp (hasSum_fintype (F ∘ f))

/-- The selected sector accounts for all original legs, including both
blocks of contracted occurrences. -/
theorem PrintedPreparedBareBranchSector.legCount {r : ℕ}
    {children : Fin r → BareEndpoint} {d : ℕ} (A : PrintedPreparedBareBranchSector children d) :
    A.val.pairs + A.val.pairs + (2 * d + 2) = 2 * ∑ i, ((children i).degree + 1) := by
  let role := jetKernelOneStepInputRole A.val.selection
    (fun i j => jetKernelOneStepColorRepresentative (A.val.color i j))
  have h := Fintype.card_congr (firstTreeBalancedRoleEnum role A.val.balanced)
  change Fintype.card (Fin (A.val.pairs + A.val.pairs + A.val.external)) =
    Fintype.card (Fin (Fintype.card (JetKernelOneStepInputSlots (fun i => A.val.degree i + 2)))) at h
  simp only [Fintype.card_fin, JetKernelOneStepInputSlots, Fintype.card_sigma] at h
  rw [A.property.1, A.property.2] at h
  simpa only [Finset.mul_sum, Nat.mul_add, Nat.mul_one] using h

/-- At every external degree above the total bare valence, the actual
chart branch and the tested printed branch both vanish. -/
theorem printedPreparedTopBranchFibre_hasSum_above
    (D : InfraredShellData) (a : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
    (d : ℕ) (hd : (∑ i, ((children i).degree + 1)) ≤ d) (q : Probe 1 (2 * (d + 1))) :
    let O := printedPreparedTopOutput D a
    let τ : ShellTree 0 := ⟨k + 1, children⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    HasSum (fun i : {i : O.Ix // printedPreparedTopTree D a i = τ} =>
      (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol (τ.words a 0 past 0 p) d γ)) := by
  intro O τ past
  letI : IsEmpty (PrintedPreparedBareBranchSector children d) := ⟨fun A => by
    have h := A.legCount
    omega⟩
  have hsum := printedPreparedTopBranchFibre_hasSum_sector D a k children d q
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  have hz (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions 0) :
      TreeWords.symbol (τ.words a 0 past 0 p) d γ = 0 := by
    funext v
    unfold TreeWords.symbol
    refine List.sum_eq_zero fun u hu => ?_
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hu
    have h := τ.words_mem_valence_le a 0 past 0 p M hM
    change M.1 + 1 ≤ ∑ i, ((children i).degree + 1) at h
    exact dite_eq_right (by omega)
  simp only [hz, torusPairing, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero,
    mul_zero, tsum_zero, Finset.sum_const_zero]
  exact hsum

/-- At degrees six and above, the receiving branch is obtained from the
raw branch equality by the same single field normalization on both sides. -/
theorem printedPreparedShellOneBareBranchFibre_hasSum_high_of_topFibre
    (D : InfraredShellData) (a z : ℝ) (k : ℕ)
    (children : Fin (k + 2) → BareEndpoint) (d : ℕ) (hd : 2 ≤ d) (q : Probe 1 (2 * (d + 1))) :
    let O := printedPreparedTopOutput D a
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨k + 1, children⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let φ := preparedParentCellProbe D q
    HasSum (fun i : {i : O.Ix // printedPreparedTopTree D a i = τ} =>
      (O.term i.val).lowForm (2 * d) φ)
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol (τ.words a 0 past 0 p) d γ)) →
    HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
      (S.term i.val).lowForm (2 * d) φ)
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) := by
  intro O S τ past φ h
  let c := rescaleEven z d
  have hPair (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions 0) :
      torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ) =
      c * torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol (τ.words a 0 past 0 p) d γ) := by
    have hh := funext (barePrepared_highSymbol z (τ.words a 0 past 0 p) hd γ)
    rw [hh]
    exact torusPairing_const_mul (n := 2 * d + 1) (preparedParentChargeProbe q γ) c _
  simp only [hPair, tsum_mul_left, ← Finset.mul_sum]
  rw [mul_left_comm]
  refine (h.mul_left c).congr_fun fun i => ?_
  let K := O.term i.val
  let ζ : ℂ := 1 + (z : ℂ)
  have hv (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
      (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).value (2 * d + 2) α x =
        (K.smul c).value (2 * d + 2) α x := by
    rw [receivingPlaquette_value_eq_of_four_lt D 1 _ _ (by omega)]
    have hhalf : (2 * d + 2) / 2 = d + 1 := by omega
    simp [JetKernel.normalize, JetKernel.smul, hhalf, ζ, c, rescaleEven, inv_pow]
  change (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).lowForm (2 * d) φ =
    c * K.lowForm (2 * d) φ
  calc
    _ = (K.smul c).lowForm (2 * d) φ := by simp only [JetKernel.lowForm, hv]
    _ = _ := K.lowForm_smul _ _ _

end TiltedIsing.Impl.Reference.GMT17Printed
