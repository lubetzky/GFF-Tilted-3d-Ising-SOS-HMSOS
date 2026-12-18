-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchPlacement
import Mathlib.Tactic

/-! # Summation of the signed shell-zero physical placements -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Each finite-sector row of the actual shell-zero chart has a summable
physical placement expansion. This applies the product-top majorant
before regrouping the finite charge choices. -/
theorem printedPreparedTopBranchPlacement_hasSum_of_packetRows
    {k d : ℕ} (D : InfraredShellData) (a : ℝ) (children : Fin (k + 2) → BareEndpoint)
    (q : Probe 1 (2 * (d + 1))) (S : PrintedPreparedBareBranchSector children d)
    (π : Equiv.Perm (Fin S.val.external)) :
    let A := S.val
    let m := A.pairs + A.pairs
    let N (i : Fin (k + 2)) := 2 * ((children i).degree + 1)
    let Z := ((i : Fin (k + 2)) → Equiv.Perm (Fin (N i))) × (Fin (k + 2) → Position)
    let h : A.external = 2 * (d + 1) := S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one])
    let p (i : Fin A.external) := Fin.cast h (π i)
    let φ := preparedParentCellProbe D q
    let ψ : JetLowFamily (chartCellSamplingRadius D 1) A.external :=
      fun j => φ (Fin.cast h j)
    let row := printedPreparedTopBranchPacketRow D a children A ψ π
    Summable row →
    HasSum (fun z : Z =>
      (∏ i, (children i).activity a) * (∏ i, (Equiv.Perm.sign (z.1 i) : ℂ)) *
        printedPreparedBareBranchPlacementTerm D q S π
          (fun b => z.2 b.1 + (children b.1).sites (z.1 b.1 b.2)))
      (∑ b : Fin m → Fin 4, ∑' x : Fin (m + A.external) → Position,
        row (fun j => ((Fin.append b (q.color ∘ p) j, JetMultiIndex.zero), x j))) := by
  classical
  intro A m N Z h p φ ψ row hs
  let E := printedPreparedBareBranchSlots S
  let coeff (z : Z) := (∏ i, (children i).activity a) * (∏ i, (Equiv.Perm.sign (z.1 i) : ℂ))
  let X (z : Z) (j : PlaneSlot (fun i => (children i).degree)) :=
    z.2 j.1 + (children j.1).sites (z.1 j.1 j.2)
  let α (b : Fin m → Fin 4) := Fin.append b (q.color ∘ p)
  let V (z : Z) (b : Fin m → Fin 4) (j : PlaneSlot (fun i => (children i).degree)) :=
    chartConstantSiteVector (X z j) (α b (E j))
  let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
  let v (z : Z) (b : Fin m → Fin 4) (j : Fin (m + A.external)) : JetLeg × Position :=
    ((α b j, JetMultiIndex.zero), chartSiteCell (X z (E.symm j)))
  let M (z : Z) (b : Fin m → Fin 4) : Prop :=
    ∀ i, A.mask i (fun j => ((v z b) ((A.family.words i).get j)).1)
  let C (z : Z) (b : Fin m → Fin 4) :=
    gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
      (jetKernelOneStepCovariance g (fun j => v z b (Fin.castAdd A.external j)))
  let T (z : Z) (b : Fin m → Fin 4) :=
    ∏ j, ψ.jetValue (π j) (v z b (Fin.natAdd m j)).1 (v z b (Fin.natAdd m j)).2
  let test (z : Z) (b : Fin m → Fin 4) := if M z b then C z b * T z b else 0
  let old (b : Fin m → Fin 4) (z : Z) :=
    (∏ i, (children i).activity a * (Equiv.Perm.sign (z.1 i) : ℂ) *
      ∏ j : Fin (N i), V z b ⟨i, j⟩) * test z b
  let val (b : Fin m → Fin 4) := ∑' x : Fin (m + A.external) → Position,
    row (fun j => ((α b j, JetMultiIndex.zero), x j))
  let spatial : ((i : Fin (k + 2)) → Fin (N i) → Position) ≃
      (Fin (m + A.external) → Position) :=
    ⟨fun x j => x (E.symm j).1 (E.symm j).2, fun x i j => x (E ⟨i,j⟩),
      fun x => by
        funext i j
        exact congrArg (fun b : PlaneSlot (fun i => (children i).degree) => x b.1 b.2)
          (E.symm_apply_apply ⟨i,j⟩),
      fun x => by
        funext j
        exact congrArg x (E.apply_symm_apply j)⟩
  have H (b : Fin m → Fin 4) : HasSum (old b) (val b) := by
    let F (x : Fin (m + A.external) → Position) := row (fun j => ((α b j, JetMultiIndex.zero), x j))
    have hv : (∑' x, F (spatial x)) = val b := spatial.tsum_eq F
    rw [← hv]
    exact printedPreparedTopBranch_chargeRow_hasSum_of_packetRows D a children S ψ π (α b) hs
  have hprod (z : Z) (b : Fin m → Fin 4) :
      (∏ i, (children i).activity a * (Equiv.Perm.sign (z.1 i) : ℂ) *
        ∏ j : Fin (N i), V z b ⟨i, j⟩) =
      coeff z * ∏ j, chartConstantSiteVector (X z (E.symm j)) (α b j) := by
    simp only [Finset.prod_mul_distrib, coeff]
    rw [← Fintype.prod_sigma]
    refine congrArg (_ * ·) ((E.symm.prod_comp (V z b)).symm.trans ?_)
    exact Finset.prod_congr rfl fun j _ => by simp only [V, Equiv.apply_symm_apply]
  let new (z : Z) (b : Fin m → Fin 4) :=
    (∏ j, chartConstantSiteVector (X z (E.symm j)) (α b j)) * test z b
  have hTest (z : Z) :
      printedPreparedBareBranchPlacementTerm D q S π (X z) = ∑ b, new z b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    let W := ∏ j, chartConstantSiteVector (X z (E.symm j)) (α b j)
    let B : Fin A.pairs → Fin (k + 2) := A.family.blackVertex
    let L : Fin A.pairs → Fin (k + 2) := A.family.whiteVertex
    let v₀ (j : Fin m) := chartZeroJetSite (b j) (chartSiteCell (X z (E.symm (Fin.castAdd A.external j))))
    let C₀ := gaussianReplicaConnectedMoment B L (jetKernelOneStepCovariance g v₀)
    let T₀ := ∏ j, (preparedParentCellProbe D q).jetValue (p j)
      (q.color (p j), JetMultiIndex.zero) (chartSiteCell (X z (E.symm (Fin.natAdd m j))))
    change (if M z b then W * C₀ * T₀ else 0) = W * (if M z b then C z b * T z b else 0)
    have hC : C z b = C₀ := by
      change gaussianReplicaConnectedMoment B L (jetKernelOneStepCovariance g
        (fun j => v z b (Fin.castAdd A.external j))) = gaussianReplicaConnectedMoment B L
        (jetKernelOneStepCovariance g v₀)
      apply congrArg (fun f : Fin m → JetLeg × Position =>
        gaussianReplicaConnectedMoment B L (jetKernelOneStepCovariance g f))
      funext j
      simp only [v, v₀, α, chartZeroJetSite, Fin.append_left]
    have hT : T z b = T₀ := by
      refine Finset.prod_congr rfl fun j _ => ?_
      let x := chartSiteCell (X z (E.symm (Fin.natAdd m j)))
      change ψ.jetValue (π j) (α b (Fin.natAdd m j), JetMultiIndex.zero) x =
        ψ.jetValue (π j) (q.color (p j), JetMultiIndex.zero) x
      have hα : α b (Fin.natAdd m j) = q.color (p j) := Fin.append_right _ _ _
      rw [hα]
    rw [hC, hT]
    by_cases hM : M z b
    · rw [ite_eq_left hM, ite_eq_left hM, mul_assoc]
    · rw [ite_eq_right hM, ite_eq_right hM, mul_zero]
  change HasSum (fun z => coeff z * printedPreparedBareBranchPlacementTerm D q S π (X z)) (∑ b, val b)
  refine (hasSum_sum (s := Finset.univ) (fun b _ => H b)).congr_fun fun z => ?_
  rw [hTest z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only [old, new]
  rw [hprod z b]
  dsimp only [coeff]
  ring

/-- The complete raw shell-zero branching fibre has the printed
physical placement value in every positive external degree. The
common interval is chosen before arity, depth-zero contour, and probe. -/
theorem printedPreparedTopBranchFibre_hasSum_physical (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r →
      ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
        (d : ℕ) (q : Probe 1 (2 * (d + 1))),
          let O := printedPreparedTopOutput D a
          let τ : ShellTree 0 := ⟨k + 1, children⟩
          let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
          HasSum
            (fun i : {i : O.Ix // printedPreparedTopTree D a i = τ} =>
              (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
            (printedPreparedFibreFactor (2 * (d + 1)) *
              ∑ γ : Fin (2 * (d + 1)) → Fin 4,
                ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
                  (TreeWords.symbol (τ.words a 0 past 0 p) d γ)) := by
  classical
  obtain ⟨r, hr, raw⟩ := printedPreparedTopBranchFibre_hasSum_fastCharges D
  obtain ⟨s, hs, packet⟩ := printedPreparedTopBranch_lowForm_eq_packetRows D
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro a ha k children d q O τ past
  let branchSectorFintype := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children d
  let χ := printedPreparedFibreFactor (2 * (d + 1))
  let N (i : Fin (k + 2)) := 2 * ((children i).degree + 1)
  let I := (i : Fin (k + 2)) → Equiv.Perm (Fin (N i))
  let U := Fin (k + 2) → Position
  let Z := I × U
  let act := ∏ i, (children i).activity a
  let ins := ((k + 2).factorial : ℂ)⁻¹
  let deg := ∏ i, ((N i).factorial : ℂ)
  let Q (u : U) := act *
    ∑ R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree),
      printedPreparedBareBranchFastWeight children (fun i => u i.succ - u 0) R *
        ∏ i, let b := R i
          let x := u b.1 + (children b.1).sites b.2
          chartConstantSiteVector x (q.color i) *
            packetAt (q.packet i) (x - chartCellSite (q.color i) 0)
  let B (S : PrintedPreparedBareBranchSector children d) (π : Equiv.Perm (Fin S.val.external))
      (z : Z) := act * (∏ i, (Equiv.Perm.sign (z.1 i) : ℂ)) *
    printedPreparedBareBranchPlacementTerm D q S π
      (fun b => z.2 b.1 + (children b.1).sites (z.1 b.1 b.2))
  let V (S : PrintedPreparedBareBranchSector children d) (π : Equiv.Perm (Fin S.val.external)) :=
    let A := S.val
    let m := A.pairs + A.pairs
    let h : A.external = 2 * (d + 1) := S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one])
    let ψ := fun j => preparedParentCellProbe D q (Fin.cast h j)
    ∑ b : Fin m → Fin 4, ∑' x : Fin (m + A.external) → Position,
      printedPreparedTopBranchPacketRow D a children A ψ π
        (fun j => ((Fin.append b (fun i => q.color (Fin.cast h (π i))) j, JetMultiIndex.zero), x j))
  have hB (S : PrintedPreparedBareBranchSector children d) (π : Equiv.Perm (Fin S.val.external)) :
      HasSum (B S π) (V S π) :=
    printedPreparedTopBranchPlacement_hasSum_of_packetRows D a children q S π
      ((packet a (ha.trans_le (min_le_right _ _)) k (2 * d) children S.val S.property.2 q).1 π)
  let C (S : PrintedPreparedBareBranchSector children d) (z : Z) :=
    S.val.family.wickSign * ∑ π : Equiv.Perm (Fin S.val.external), (Equiv.Perm.sign π : ℂ) * B S π z
  let W (S : PrintedPreparedBareBranchSector children d) :=
    S.val.family.wickSign * ∑ π : Equiv.Perm (Fin S.val.external), (Equiv.Perm.sign π : ℂ) * V S π
  have hC (S : PrintedPreparedBareBranchSector children d) : HasSum (C S) (W S) :=
    (hasSum_sum (s := Finset.univ) (fun π _ => (hB S π).mul_left (Equiv.Perm.sign π : ℂ))).mul_left _
  have hG : HasSum (fun z : Z => Q z.2) (∑ S, W S) := by
    refine (hasSum_sum (s := Finset.univ) (fun S _ => hC S)).congr_fun fun z => ?_
    have h := printedPreparedBareBranch_placement_sum D (by omega : 0 < k + 1) children d q z.2 z.1
    calc
      _ = act * ((∏ i, (Equiv.Perm.sign (z.1 i) : ℂ)) *
          ∑ S : PrintedPreparedBareBranchSector children d,
            S.val.family.wickSign * ∑ π : Equiv.Perm (Fin S.val.external),
              (Equiv.Perm.sign π : ℂ) * printedPreparedBareBranchPlacementTerm D q S π
                (fun b => z.2 b.1 + (children b.1).sites (z.1 b.1 b.2))) := congrArg (act * ·) h.symm
      _ = ∑ S, C S z := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        change _ = S.val.family.wickSign * ∑ π : Equiv.Perm (Fin S.val.external),
          (Equiv.Perm.sign π : ℂ) * B S π z
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        dsimp only [B]
        ring
  have hQ : Summable Q := by
    exact hG.summable.comp_injective (i := fun u : U => (((fun _ => 1) : I), u))
      (fun _ _ h => congrArg Prod.snd h)
  have hRep : (∑ S, W S) = deg * ∑' u : U, Q u := by
    rw [← hG.tsum_eq, hG.summable.tsum_prod' hG.summable.prod_factor]
    change (∑' _ : I, ∑' u : U, Q u) = _
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hCard : ((Fintype.card I : ℕ) : ℂ) = deg := by
      simp only [I, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin, Nat.cast_prod, deg]
    rw [hCard]
  let e : U ≃ (Fin (k + 1) → Position) × Position :=
    ⟨fun u => (fun i => u i.succ - u 0, u 0),
      fun p => Fin.cases p.2 (fun i => p.1 i + p.2),
      fun u => by funext i; refine Fin.cases rfl (fun j => ?_) i; exact sub_add_cancel _ _,
      fun p => Prod.ext (funext fun i => add_sub_cancel_right _ _) rfl⟩
  have hPrint := printedPreparedBareBranchFast_hasSum_placements D a k children d q
  have hQ' : Summable (fun z => ins * Q (e.symm z)) :=
    (hQ.comp_injective e.symm.injective).mul_left ins
  have hCompare :
      ins * (∑' u, Q u) =
        ∑ γ : Fin (2 * (d + 1)) → Fin 4,
          ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol (τ.words a 0 past 0 p) d γ) := by
    rw [← e.symm.tsum_eq Q, ← tsum_mul_left, hQ'.tsum_prod' hQ'.prod_factor]
    rw [← hPrint.tsum_eq]
    refine tsum_congr fun t => tsum_congr fun u => ?_
    -- The same common anchor translates each relative occurrence to its absolute site.
    have h (b : PlaneSlot (fun i => (children i).degree)) :
        e.symm (t,u) b.1 + (children b.1).sites b.2 =
          printedPreparedBarePlacedSite children t b + u := by
      rcases b with ⟨i,j⟩
      revert j
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        change u + (children 0).sites j = 0 + (children 0).sites j + u
        rw [zero_add, add_comm]
      · intro j
        change (t i + u) + (children i.succ).sites j = t i + (children i.succ).sites j + u
        abel
    have hrel (i : Fin (k + 1)) : e.symm (t,u) i.succ - e.symm (t,u) 0 = t i :=
      add_sub_cancel_right _ _
    simp only [Q, funext hrel, h]
    ring
  let S₀ := fun i : {i : O.Ix // printedPreparedTopTree D a i = τ} =>
    (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q)
  have hStart := raw a (ha.trans_le (min_le_left _ _)) k children d q
  have hF : HasSum S₀ ((ins * χ * deg⁻¹) * (∑ S, W S)) := by
    convert hStart using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    let F := ∑ π : Equiv.Perm (Fin S.val.external), (Equiv.Perm.sign π : ℂ) * V S π
    change ins * χ * deg⁻¹ * (S.val.family.wickSign * F) =
      ins * χ * (deg⁻¹ * S.val.family.wickSign) * F
    ring
  have hdeg : deg ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    by exact_mod_cast Nat.factorial_ne_zero (N i)
  rw [hRep, show (ins * χ * deg⁻¹) * (deg * ∑' u : U, Q u) =
    χ * (ins * ∑' u : U, Q u) by field_simp, hCompare] at hF
  exact hF

/-- The shell-one receiving fibre of a bare branch agrees with the
prepared printed fibre in degrees six and above. The interval is
independent of the receiving ratio, the branch, and the probe. -/
theorem printedPreparedShellOneBareBranchFibre_hasSum_high (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r →
      ∀ (z : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
        (d : ℕ), 2 ≤ d → ∀ q : Probe 1 (2 * (d + 1)),
          let S := printedPreparedShellOneSeed D a z
          let τ : ShellTree 0 := ⟨k + 1, children⟩
          let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
          HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
            (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
            (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
              ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
                (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) := by
  obtain ⟨r, hr, h⟩ := printedPreparedTopBranchFibre_hasSum_physical D
  exact ⟨r, hr, fun a ha z k children d hd q =>
    printedPreparedShellOneBareBranchFibre_hasSum_high_of_topFibre D a z k children d hd q
      (h a ha k children d q)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
