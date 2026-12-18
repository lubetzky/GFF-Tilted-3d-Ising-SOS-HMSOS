-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairChargeRows
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairRawJointTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPhysical
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPlacement
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeRows
import Mathlib.Tactic

/-! # Physical translation of the two mixed fast blocks -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem mixedContour_pair_mask (D : InfraredShellData)
    {j N : ℕ} (h : Hist j) (b : Fin 2 → Fin 4) (α : Fin N → Fin 4)
    (x : Fin 2 → Position) (y : Fin N → Position)
    (hn : ¬ PrintedPreparedBareOrdered (m := 1)
      (fun i => ((Fin.append b α i, JetMultiIndex.zero), Fin.append x y i))) :
    ((chartTwoStartUnitCandidate D).pair h).value
      (chartZeroJetSite (b 0) (x 0)) (chartZeroJetSite (b 1) (x 1)) = 0 := by
  apply chartPoint_pairing_zero_of_not_black_white D h (b 0, x 0) (b 1, x 1)
  intro hb
  apply hn
  constructor <;> intro i <;> rw [Fin.eq_zero i]
  · exact hb.1
  · exact hb.2.trans_ne (by decide)

/-- The ordered charge weight of one fixed physical pair. -/
@[expose] noncomputable def printedPreparedMixedPairWeight {j : ℕ}
    (D : InfraredShellData) (h : Hist j) (b : Fin 2 → Fin 4) (x : Fin 2 → Position) : ℂ :=
  chartConstantSiteVector (x 0) (b 0) * chartConstantSiteVector (x 1) (b 1) *
    ((chartTwoStartUnitCandidate D).pair h).value
      (chartZeroJetSite (b 0) (chartSiteCell (x 0))) (chartZeroJetSite (b 1) (chartSiteCell (x 1)))

private theorem mixedContour_pairWeight_sum {j : ℕ}
    (D : InfraredShellData) (h : Hist j) (x : Fin 2 → Position) :
    (∑ b : Fin 2 → Fin 4, printedPreparedMixedPairWeight D h b x) =
      ∑ α : Fin 4, ∑ β : Fin 4, chartConstantSiteVector (x 0) α * chartConstantSiteVector (x 1) β *
        ((chartTwoStartUnitCandidate D).pair h).value
          (chartZeroJetSite α (chartSiteCell (x 0))) (chartZeroJetSite β (chartSiteCell (x 1))) := by
  let G (p : Fin 4 × Fin 4) := chartConstantSiteVector (x 0) p.1 * chartConstantSiteVector (x 1) p.2 *
    ((chartTwoStartUnitCandidate D).pair h).value
      (chartZeroJetSite p.1 (chartSiteCell (x 0))) (chartZeroJetSite p.2 (chartSiteCell (x 1)))
  change _ = ∑ α : Fin 4, ∑ β : Fin 4, G (α, β)
  rw [← Fintype.sum_prod_type (f := G)]
  exact Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _ _ (fun _ => rfl)

/-- The ordered retained packet on the final physical sites of the mixed path. -/
@[expose] noncomputable def printedPreparedMixedPacket {N : ℕ} (q : Probe 2 N)
    (x : Fin N → Position) : ℂ :=
  ∏ i, chartConstantSiteVector (x i) (q.color i) *
    packetAt (q.packet i) (x i - chartCellSite (q.color i) 0)

/-- The original contour coefficient at two specified fast charge
assignments can be tested on a common physical anchor. Both lines
retain their original occurrences. The full anchor series is summable
for each permutation. -/
theorem printedPreparedMixedContourRow_tsum_anchor
    (D : InfraredShellData) (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint)
    (d : ℕ) (hd : d + 2 = e.degree) (q : Probe 2 (2 * (d + 1)))
    (b₀ b₁ : Fin 2 → Fin 4) :
    let N := 2 * (d + 1)
    let M := 2 + (2 + N)
    let hn : M = 2 * (e.degree + 1) := by dsimp [M, N]; omega
    let h₀ : Hist 0 := fun _ => (0, 0)
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let h₁ := preparedParentCellFiniteHistory s
    let g₀ := (chartTwoStartUnitCandidate D).pair h₀
    let g₁ := (chartTwoStartUnitCandidate D).pair h₁
    let α := Fin.append b₀ (Fin.append b₁ q.color)
    let F := printedPreparedMixedContourRow g₀ g₁ D a e q
    let A (σ : Equiv.Perm (Fin (2 * (e.degree + 1)))) (t : Position) :=
      let x (i : Fin M) := t + e.sites (σ (Fin.cast hn i))
      printedPreparedMixedPairWeight D h₀ b₀ (fun i => x (Fin.castAdd (2 + N) i)) *
      printedPreparedMixedPairWeight D h₁ b₁ (fun i => x (Fin.natAdd 2 (Fin.castAdd N i))) *
      printedPreparedMixedPacket q (fun i => x (Fin.natAdd 2 (Fin.natAdd 2 i)))
    (∀ σ, Summable (A σ)) ∧
      (∑' x : Fin M → Position, F (fun i => ((α i, JetMultiIndex.zero), x i))) =
        e.activity a * ∑ σ, (Equiv.Perm.sign σ : ℂ) * ∑' t, A σ t := by
  classical
  intro N M hn h₀ s h₁ g₀ g₁ α F A
  let n := 2 * (e.degree + 1)
  let E := finCongr hn
  let a' (i : Fin n) := α (E.symm i)
  let r (i : Fin N) := Fin.natAdd 2 (Fin.natAdd 2 i)
  let x₀ (x : Fin M → Position) (i : Fin 2) := x (Fin.castAdd (2 + N) i)
  let x₁ (x : Fin M → Position) (i : Fin 2) := x (Fin.natAdd 2 (Fin.castAdd N i))
  let L₀ (x : Fin M → Position) :=
    g₀.value (chartZeroJetSite (b₀ 0) (x₀ x 0)) (chartZeroJetSite (b₀ 1) (x₀ x 1))
  let L₁ (x : Fin M → Position) :=
    g₁.value (chartZeroJetSite (b₁ 0) (x₁ x 0)) (chartZeroJetSite (b₁ 1) (x₁ x 1))
  let Q (x : Fin M → Position) :=
    ∏ i, (preparedParentCellProbe D q).jetValue i (q.color i, JetMultiIndex.zero) (x (r i))
  have hrow (x : Fin M → Position) :
      F (fun i => ((α i, JetMultiIndex.zero), x i)) =
        (printedPreparedBareTerm a e).value M (fun i => (α i, JetMultiIndex.zero)) x *
          L₀ x * L₁ x * Q x := by
    unfold F printedPreparedMixedContourRow
    dsimp only
    simp only [Matrix.det_fin_one, jetKernelOneStepCovariance, α,
      Fin.append_left, Fin.append_right]
    change (if _ ∧ _ then _ * L₀ x * L₁ x * Q x else 0) = _
    split_ifs with H
    · rfl
    · by_cases htop : PrintedPreparedBareOrdered (m := 1)
          (fun i => ((α i, JetMultiIndex.zero), x i))
      · have hinner : ¬ PrintedPreparedBareOrdered (m := 1)
            (fun i => ((Fin.append b₁ q.color i, JetMultiIndex.zero), x (Fin.natAdd 2 i))) := by
          intro h
          apply H
          exact ⟨htop, h⟩
        have he : Fin.append (x₁ x) (fun i => x (r i)) = fun i => x (Fin.natAdd 2 i) := by
          funext i
          exact Fin.addCases (fun j => Fin.append_left _ _ j)
            (fun j => Fin.append_right _ _ j) i
        have hL : L₁ x = 0 := mixedContour_pair_mask D h₁ b₁ q.color (x₁ x) (fun i => x (r i))
          (by rw [he]; exact hinner)
        rw [hL, mul_zero, zero_mul]
      · have he : Fin.append (x₀ x) (fun i => x (Fin.natAdd 2 i)) = x := by
          funext i
          exact Fin.addCases (fun j => Fin.append_left _ _ j)
            (fun j => Fin.append_right _ _ j) i
        have hL : L₀ x = 0 := mixedContour_pair_mask D h₀ b₀ (Fin.append b₁ q.color)
          (x₀ x) (fun i => x (Fin.natAdd 2 i)) (by rw [he]; exact htop)
        rw [hL, mul_zero, zero_mul, zero_mul]
  let H (x : Fin n → Position) := L₀ (x ∘ E) * L₁ (x ∘ E)
  let R : Fin N ↪ Fin n :=
    ⟨fun i => E (r i), fun i k h => by
      have he := congrArg Fin.val (E.injective h)
      apply Fin.ext
      simp only [r, Fin.val_natAdd] at he
      omega⟩
  have hR (i : Fin N) : a' (R i) = q.color i := by
    change α (E.symm (E (r i))) = q.color i
    rw [Equiv.symm_apply_apply]
    simp only [α, r, Fin.append_right]
  let B (x : Fin n → Position) := H x *
    ∏ i, (preparedParentCellProbe D q).jetValue i (a' (R i), JetMultiIndex.zero) (x (R i))
  obtain ⟨B₀, B₁, hB₀, hB₁, hb₀, hb₁⟩ := mixedPair_covariance_bound D a w z hz e
  have hH (x : Fin n → Position) : ‖H x‖ ≤ B₀ * B₁ := by
    have hp (g : JetKernelOneStepPairingData chartCellFermi) (b : Fin 2 → Fin 4)
        (y : Fin 2 → Position) :
        (jetKernelOneStepCovariance (q := 1) g.value
          (fun i => chartZeroJetSite (b i) (y i))).det =
          g.value (chartZeroJetSite (b 0) (y 0)) (chartZeroJetSite (b 1) (y 1)) := by
      rw [Matrix.det_fin_one]
      rfl
    unfold H L₀ L₁
    rw [norm_mul, ← hp g₀ b₀ (x₀ (x ∘ E)), ← hp g₁ b₁ (x₁ (x ∘ E))]
    exact mul_le_mul (hb₀ _) (hb₁ _) (norm_nonneg _) hB₀
  let A' (σ : Equiv.Perm (Fin n)) (t : Position) :=
    B (fun i => chartSiteCell (t + e.sites (σ i))) *
      ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (a' i)
  have hS (σ : Equiv.Perm (Fin n)) : Summable (A' σ) :=
    contourDetPacket_anchor_summable D (by decide) R q a' hR (e.sites ∘ σ) H
      (B₀ * B₁) (mul_nonneg hB₀ hB₁) hH
  have hA (σ : Equiv.Perm (Fin n)) (t : Position) : A' σ t = A σ t := by
    let y (i : Fin M) := t + e.sites (σ (E i))
    let x := chartSiteCell ∘ y
    have hperm :
        (∏ i : Fin n, chartConstantSiteVector (t + e.sites (σ i)) (a' i)) =
          ∏ i : Fin M, chartConstantSiteVector (y i) (α i) := by
      symm
      apply Fintype.prod_equiv E
      intro i
      simp only [a', y, Equiv.symm_apply_apply]
    let U₀ (i : Fin 2) := chartConstantSiteVector (y (Fin.castAdd (2 + N) i)) (b₀ i)
    let U₁ (i : Fin 2) := chartConstantSiteVector (y (Fin.natAdd 2 (Fin.castAdd N i))) (b₁ i)
    let U (i : Fin N) := chartConstantSiteVector (y (r i)) (q.color i)
    have hProduct : (∏ i : Fin M, chartConstantSiteVector (y i) (α i)) =
        (U₀ 0 * U₀ 1) * ((U₁ 0 * U₁ 1) * ∏ i, U i) := by
      rw [Fin.prod_univ_add (a := 2), Fin.prod_univ_add (a := 2)]
      simp only [α, Fin.append_right]
      change (∏ i, U₀ i) * ((∏ i, U₁ i) * ∏ i, U i) = _
      rw [Fin.prod_univ_two U₀, Fin.prod_univ_two U₁]
    have hp (i : Fin N) :
        U i * (preparedParentCellProbe D q).jetValue i (q.color i, JetMultiIndex.zero) (x (r i)) =
        U i * packetAt (q.packet i) (y (r i) - chartCellSite (q.color i) 0) :=
      contourRetained_packet_mul_weight D (j := 2) (p := 2*d+1) (by decide) q i (y (r i))
    have hQ : (∏ i, U i) * Q x = printedPreparedMixedPacket q (y ∘ r) := by
      unfold Q
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => hp i)
    unfold A'
    rw [hperm, hProduct]
    have hB : B (fun i => chartSiteCell (t + e.sites (σ i))) = L₀ x * L₁ x * Q x := by
      simp only [B, H, hR]
      rfl
    rw [hB]
    calc
      _ = ((U₀ 0 * U₀ 1 * L₀ x) * (U₁ 0 * U₁ 1 * L₁ x)) * ((∏ i, U i) * Q x) := by ring
      _ = _ := by rw [hQ]; rfl

  refine ⟨fun σ => (hS σ).congr (hA σ), ?_⟩
  have hPlace := printedPreparedBareTerm_weighted_tsum_of_summable a e a' B hS
  let Ex := Equiv.arrowCongr E (Equiv.refl Position)
  have hsum :
      (∑' x : Fin M → Position, F (fun i => ((α i, JetMultiIndex.zero), x i))) =
      ∑' x : Fin n → Position, (printedPreparedBareTerm a e).value n
        (fun i => (a' i, JetMultiIndex.zero)) x * B x := by
    rw [← Ex.tsum_eq]
    apply tsum_congr
    intro x
    rw [hrow]
    have hx (i : Fin M) : Ex x (E i) = x i := by
      change x (E.symm (E i)) = x i
      rw [Equiv.symm_apply_apply]
    have hK : (printedPreparedBareTerm a e).value M (fun i => (α i, JetMultiIndex.zero)) x =
        (printedPreparedBareTerm a e).value n (fun i => (a' i, JetMultiIndex.zero)) (Ex x) := by
      have hc := bareKernel_value_cast hn (printedPreparedBareTerm a e)
        (fun i => (a' i, JetMultiIndex.zero)) (Ex x)
      change (printedPreparedBareTerm a e).value M
        (fun i => (a' (E i), JetMultiIndex.zero)) (fun i => Ex x (E i)) = _ at hc
      simpa only [a', Equiv.symm_apply_apply, hx] using hc
    rw [hK]
    have hxx : (Ex x) ∘ E = x := funext hx
    have hxr (i : Fin N) : Ex x (R i) = x (r i) := hx _
    simp only [B, H, hxx, hR, hxr, Q, mul_assoc]
  rw [hsum, hPlace]
  change (e.activity a * ∑ σ, (Equiv.Perm.sign σ : ℂ) * ∑' t, A' σ t) = _
  simp only [hA]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
