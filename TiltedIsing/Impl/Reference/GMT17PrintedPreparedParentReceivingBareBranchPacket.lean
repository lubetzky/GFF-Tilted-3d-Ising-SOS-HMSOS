-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchSector
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchSpatial
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTop
import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopControl
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCanonicalForest
import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumClasses
import TiltedIsing.Impl.RG.JetKernelOneStepWickPhysicalMass
import Mathlib.Tactic

/-! # The complete tested canonical branch at shell zero -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal InnerProductSpace

/-- The bound at the actual product top gives a pinned majorant for every
ordered family of bare children. The coupling radius precedes the arity,
contours, and occurrence masks. -/
theorem printedPreparedTopBranch_pinnedMajorant (D : InfraredShellData) :
    let g : JetKernelOneStepPairingData chartCellFermi :=
      (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    ∃ r T : ℝ, 0 < r ∧ 0 < T ∧ (∀ x y, ‖g.value x y‖ ≤ T ^ 2) ∧
      ∀ a : ℝ, |a| < r → ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
        (A : JetKernelOneStepColorDatum (k + 2)),
        let pin : Fin A.external := ⟨0, by
          have h := A.nonconstant
          change 2 ≤ A.external at h
          omega⟩
        Summable (fun v : {v : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position //
          (v (Fin.natAdd (A.pairs + A.pairs) pin)).2 = 0} =>
          jetKernelOneStepCompleteMajorant A.family g.value
            (jetKernelOneStepMaskedInput A.family A.mask
              (fun i => printedPreparedBareTerm a (children i))) T (fun _ _ => 1) v.val) := by
  intro g
  obtain ⟨κ, c₁, cΓ, hκ, _, _, hG⟩ := chartTwoStartUnit_productTopShellControl D
  obtain ⟨G⟩ := hG (0 : JetFlowLocalVector)
  let gramNormedGroup := G.normedGroup
  let gramInnerSpace := G.innerSpace
  let s := infraredScale D 0
  let Q : JetKernelTreeNormParameters := ⟨κ, 1, s, zero_lt_one, G.scale_pos⟩
  obtain ⟨r, hr, hbare⟩ := chartTwoStartUnit_bare_joinedAdmission D hκ
    (le_refl (1 : ℝ)) (E := 1) zero_lt_one
  let L (l : JetLeg) := Real.sqrt (cΓ * s) * s ^ l.2.order
  have hL (l : JetLeg) : 0 ≤ L l :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  let T := 1 + ∑ l, L l
  have hT : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ => hL l)
  have hLT (l : JetLeg) : L l ≤ T :=
    (Finset.single_le_sum (f := L) (fun l _ => hL l) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨r, T, hr, hT, ?_, ?_⟩
  · intro x y
    change ‖((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value x y‖ ≤ T ^ 2
    rw [G.gram, sq]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul ((G.left_bound x).trans (hLT x.1))
        ((G.right_bound y).trans (hLT y.1)) (norm_nonneg _) hT.le)
  · intro a ha k children A
    have hV : wickJoinedNormAt (chartCellBare a) κ 1 s < ⊤ :=
      ((hbare Q le_rfl le_rfl rfl a ha).2).trans ENNReal.ofReal_lt_top
    rw [← printedPreparedBareTerm_joinedMass a κ 1 s] at hV
    have hK (i : Fin (k + 2)) : (printedPreparedBareTerm a (children i)).FiniteAt κ 1 s :=
      (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le G.scale_pos.le).trans_lt
        ((ENNReal.le_tsum (children i)).trans_lt hV)
    exact jetWickPhysical_pinned_majorant_summable A g G.left G.right κ 1 s
      c₁ cΓ T zero_lt_one G.kappa_nonneg G.scale_pos G.line_pos.le G.gram_pos
      hT.le G.gram G.left_bound G.right_bound G.line_summable G.line_bound _ hK

/-- The signed connected replica coefficient at the original canonical
mask, with a specified permutation of the retained packets. -/
@[expose] noncomputable def printedPreparedTopBranchPacketRow
    {s : ℕ} (D : InfraredShellData) (a : ℝ) (children : Fin s → BareEndpoint)
    (A : JetKernelOneStepColorDatum s) {R : ℝ} (φ : JetLowFamily R A.external)
    (π : Equiv.Perm (Fin A.external))
    (v : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position) : ℂ :=
  let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
  let K := fun i => printedPreparedBareTerm a (children i)
  jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask K) v *
    gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
      (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd A.external j))) *
    ∏ j : Fin A.external, φ.jetValue (π j)
      (v (Fin.natAdd (A.pairs + A.pairs) j)).1 (v (Fin.natAdd (A.pairs + A.pairs) j)).2

/-- Each complete canonical branch test is an absolutely summable
spatial sum of signed connected coefficients. Both the signed retained
permutation and the original mask stay on the same occurrence tuple. -/
theorem printedPreparedTopBranch_lowForm_eq_packetRows (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r →
      ∀ (k n : ℕ) (children : Fin (k + 2) → BareEndpoint)
        (A : JetKernelOneStepColorDatum (k + 2)) (hA : A.external = n + 2) (q : Probe 1 (n + 2)),
        let O := printedPreparedTopOutput D a
        let φ := preparedParentCellProbe D q
        let ψ : JetLowFamily (chartCellSamplingRadius D 1) A.external := fun j => φ (Fin.cast hA j)
        let row := printedPreparedTopBranchPacketRow D a children A ψ
        (∀ π, Summable (row π)) ∧
          (O.term (.inr (.inr ⟨k, A, children⟩))).lowForm n φ =
            (((k + 2).factorial : ℂ)⁻¹ * ((n + 2).factorial : ℂ)⁻¹ *
              (((n + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization A.family *
                A.family.wickSign)) *
              ∑ π : Equiv.Perm (Fin A.external), (Equiv.Perm.sign π : ℂ) * ∑' v, row π v := by
  obtain ⟨r, T, hr, hT, hcov, H⟩ := printedPreparedTopBranch_pinnedMajorant D
  refine ⟨r, hr, ?_⟩
  intro a ha k n children A hA q O φ ψ row
  let g : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let K := fun i => printedPreparedBareTerm a (children i)
  let heven (i : Fin (k + 2)) : Even (A.family.words i).length := (A.length i).symm ▸ A.even i
  let M := jetKernelOneStepMaskedInput A.family A.mask K
  let F σ v := jetWickMatchingTerm A.family g.value M σ v
  let P (π : Equiv.Perm (Fin A.external)) (v : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position) :=
    ∏ j : Fin A.external, ψ.jetValue (π j)
      (v (Fin.natAdd (A.pairs + A.pairs) j)).1 (v (Fin.natAdd (A.pairs + A.pairs) j)).2
  have hφ := preparedParentCellProbe_summableFirst D le_rfl q
  have hψ (l : JetLeg) : Summable (fun x => ‖ψ.jetValue (Fin.cast hA.symm 0) l x‖) := by
    simpa only [ψ, JetLowFamily.jetValue, Fin.cast_cast, Fin.cast_eq_self] using hφ l
  have hpEq : Fin.cast hA.symm 0 = (⟨0, by
    have h := A.nonconstant
    change 2 ≤ A.external at h
    omega⟩ : Fin A.external) := Fin.ext rfl
  have hpin : Summable (fun v : {v : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position //
      (v (Fin.natAdd (A.pairs + A.pairs) (Fin.cast hA.symm 0))).2 = 0} =>
        jetKernelOneStepCompleteMajorant A.family g.value M T (fun _ _ => 1) v.val) := by
    rw [hpEq]
    exact H a ha k children A
  have hF (π : Equiv.Perm (Fin A.external)) (σ : Equiv.Perm (Fin A.pairs)) :
      Summable (fun v => F σ v * P π v) := by
    suffices ∀ (N : ℕ) (hN : N = n + 2)
      (B : GaussianOccurrenceFamily (Fin (k + 2)) (A.pairs + A.pairs + N))
      (he : ∀ i, Even (B.words i).length)
      (mask : (i : Fin (k + 2)) → (Fin (B.words i).length → JetLeg) → Prop)
      (χ : JetLowFamily (chartCellSamplingRadius D 1) N)
      (hχ : ∀ l, Summable (fun x => ‖χ.jetValue (Fin.cast hN.symm 0) l x‖))
      (hpin' : Summable (fun v : {v : Fin (A.pairs + A.pairs + N) → JetLeg × Position //
        (v (Fin.natAdd (A.pairs + A.pairs) (Fin.cast hN.symm 0))).2 = 0} =>
          jetKernelOneStepCompleteMajorant B g.value (jetKernelOneStepMaskedInput B mask K)
            T (fun _ _ => 1) v.val))
      (π' : Equiv.Perm (Fin N)),
        Summable (fun v : Fin (A.pairs + A.pairs + N) → JetLeg × Position =>
          jetWickMatchingTerm B g.value (jetKernelOneStepMaskedInput B mask K) σ v *
            ∏ j : Fin N, χ.jetValue (π' j)
              (v (Fin.natAdd (A.pairs + A.pairs) j)).1 (v (Fin.natAdd (A.pairs + A.pairs) j)).2) from
      this A.external hA A.family heven A.mask ψ hψ hpin π
    intro N hN B he mask χ hχ hpin' π'
    subst N
    have hh := jetWickMatchingTerm_permutedLowForm_summable B he g mask K σ T hT hcov χ
      (by intro l; simpa only [Fin.cast_eq_self] using hχ l) π'.symm hpin'
    apply (hh.congr ?_).of_norm
    intro v
    congr 2
    rw [← Equiv.prod_comp π']
    simp
  have hrow (π : Equiv.Perm (Fin A.external)) (v) :
      (∑ σ, F σ v * P π v) = row π v := by
    change (∑ σ, F σ v * P π v) =
      jetKernelOneStepInputProduct A.family M v *
        gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
          (jetKernelOneStepCovariance g.value (fun j => v (Fin.castAdd A.external j))) * P π v
    rw [diracReplicaConnectedMoment_wick_graph_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hsum (π : Equiv.Perm (Fin A.external)) :
      (∑ σ, ∑' v, F σ v * P π v) = ∑' v, row π v := by
    calc
      _ = ∑' v, ∑ σ, F σ v * P π v :=
        (Summable.tsum_finsetSum (s := Finset.univ) (fun σ _ => hF π σ)).symm
      _ = _ := tsum_congr (hrow π)
  refine ⟨fun π => (summable_sum fun σ _ => hF π σ).congr (hrow π), ?_⟩
  have hW := jetWick_output_wick_sum hA A.family A.nonconstant heven g A.mask K T hT hcov ψ hψ hpin
  have hback : (fun j => ψ (Fin.cast hA.symm j)) = φ := by funext j; simp [ψ]
  rw [hback] at hW
  change ((JetKernel.oneStepColorContraction g (k + 2) A K).smul
    (((k + 2).factorial : ℂ)⁻¹)).lowForm n φ = _
  rw [JetKernel.lowForm_smul]
  change (↑((k + 2).factorial) : ℂ)⁻¹ *
    (JetKernel.oneStepMaskedContraction g A.family A.nonconstant heven A.mask K).lowForm n φ = _
  let f := ((k + 2).factorial : ℂ)⁻¹
  let c := ((n + 2).factorial : ℂ)⁻¹
  let b := c * jetKernelOneStepDatumNormalization A.family * A.family.wickSign
  calc
    _ = f * (c * ∑ π : Equiv.Perm (Fin A.external), (Equiv.Perm.sign π : ℂ) *
        (b * ∑ σ, ∑' v, F σ v * P π v)) := congrArg (f * ·) hW
    _ = _ := by
      simp only [hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [f, c, b]; ring

/-- Fix the original complete degrees and use their increasing slot
indices to reassemble the actual canonical occurrence tuple. -/
@[expose] noncomputable def printedPreparedBareBranchSlots {r : ℕ}
    {children : Fin r → BareEndpoint} {d : ℕ} (A : PrintedPreparedBareBranchSector children d) :
    (Σ i : Fin r, Fin (2 * ((children i).degree + 1))) ≃
      Fin (A.val.pairs + A.val.pairs + A.val.external) :=
  (Equiv.sigmaCongrRight fun i => finCongr
    (by simp only [A.val.length, A.property.1, Nat.mul_add, Nat.mul_one])).trans
    A.val.family.wordSlotsEquiv

/-- The joint translation theorem applies to a fixed complete charge row
of an actual canonical branch. The summability premise is the signed
row supplied by the product-top majorant. No factor of two is inserted
when the independent physical translations are restored. -/
theorem printedPreparedTopBranch_chargeRow_hasSum_of_packetRows
    {k d : ℕ} (D : InfraredShellData) (a : ℝ) (children : Fin (k + 2) → BareEndpoint)
    (S : PrintedPreparedBareBranchSector children d)
    {R : ℝ} (φ : JetLowFamily R S.val.external) (π : Equiv.Perm (Fin S.val.external))
    (α : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4)
    (hs : Summable (printedPreparedTopBranchPacketRow D a children S.val φ π)) :
    let A := S.val
    let N := fun i => 2 * ((children i).degree + 1)
    let Z := ((i : Fin (k + 2)) → Equiv.Perm (Fin (N i))) × (Fin (k + 2) → Position)
    let e := printedPreparedBareBranchSlots S
    let β := fun i j => α (e ⟨i, j⟩)
    let v (x : (i : Fin (k + 2)) → Fin (N i) → Position)
        (j : Fin (A.pairs + A.pairs + A.external)) :=
      ((α j, JetMultiIndex.zero), x (e.symm j).1 (e.symm j).2)
    let W (w : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position) :=
      if ∀ i, A.mask i (fun j => (w ((A.family.words i).get j)).1) then
        gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
          (jetKernelOneStepCovariance ((chartTwoStartUnitCandidate D).pair
            (fun _ : Fin 1 => (0, 0))).value (fun j => w (Fin.castAdd A.external j))) *
          ∏ j : Fin A.external, φ.jetValue (π j)
            (w (Fin.natAdd (A.pairs + A.pairs) j)).1 (w (Fin.natAdd (A.pairs + A.pairs) j)).2
      else 0
    let site (z : Z) (i : Fin (k + 2)) (j : Fin (N i)) := z.2 i + (children i).sites (z.1 i j)
    HasSum (fun z : Z =>
      (∏ i, (children i).activity a * (Equiv.Perm.sign (z.1 i) : ℂ) *
        ∏ j, chartConstantSiteVector (site z i j) (β i j)) *
      W (v (fun i j => chartSiteCell (site z i j))))
      (∑' x : (i : Fin (k + 2)) → Fin (N i) → Position,
        printedPreparedTopBranchPacketRow D a children A φ π (v x)) := by
  intro A N Z e β v W site
  let F := printedPreparedTopBranchPacketRow D a children A φ π
  have hv : Function.Injective v := by
    intro x y h
    funext i j
    have he := congrArg (fun w => (w (e ⟨i, j⟩)).2) h
    change x (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 =
      y (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 at he
    rwa [Equiv.symm_apply_apply] at he
  have hrow (x : (i : Fin (k + 2)) → Fin (N i) → Position) :
      (∏ i, (printedPreparedBareTerm a (children i)).value (N i)
        (fun j => (β i j, JetMultiIndex.zero)) (x i)) * W (v x) = F (v x) := by
    let K := fun i => printedPreparedBareTerm a (children i)
    let w := v x
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let C := gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
      (jetKernelOneStepCovariance g (fun j => w (Fin.castAdd A.external j)))
    let T := ∏ j : Fin A.external, φ.jetValue (π j)
      (w (Fin.natAdd (A.pairs + A.pairs) j)).1 (w (Fin.natAdd (A.pairs + A.pairs) j)).2
    let M := fun i => A.mask i (fun j => (w ((A.family.words i).get j)).1)
    have hK (i : Fin (k + 2)) :
        (K i).value (A.family.words i).length (fun j => (w ((A.family.words i).get j)).1)
          (fun j => (w ((A.family.words i).get j)).2) =
        (K i).value (N i) (fun j => (β i j, JetMultiIndex.zero)) (x i) := by
      have hl : N i = (A.family.words i).length := by
        simp only [A, N, S.val.length, S.property.1, Nat.mul_add, Nat.mul_one]
      have hslot (j : Fin (N i)) : e ⟨i, j⟩ = (A.family.words i).get (Fin.cast hl j) := rfl
      have hword (j : Fin (N i)) :
          w ((A.family.words i).get (Fin.cast hl j)) = ((β i j, JetMultiIndex.zero), x i j) := by
        rw [← hslot j]
        dsimp only [w, v, β]
        rw [Equiv.symm_apply_apply]
      rw [canonicalForest_value_cast _ hl]
      exact congrArg₂ ((K i).value (N i))
        (funext fun j => congrArg Prod.fst (hword j))
        (funext fun j => congrArg Prod.snd (hword j))
    change (∏ i, (K i).value (N i) (fun j => (β i j, JetMultiIndex.zero)) (x i)) *
      (if ∀ i, M i then C * T else 0) =
      jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask K) w * C * T
    unfold jetKernelOneStepInputProduct jetKernelOneStepMaskedInput
    by_cases h : ∀ i, M i
    · simp only [ite_eq_left h, show ∀ i, A.mask i (fun j => (w ((A.family.words i).get j)).1)
        from h, ite_true, hK, mul_assoc]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right h, mul_zero, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),
        zero_mul, zero_mul]
  exact (printedPreparedBareBranch_spatial_hasSum_iff a children β (fun x => W (v x)) _).mp
    ((hs.comp_injective hv).hasSum.congr_fun hrow)

end TiltedIsing.Impl.Reference.GMT17Printed
