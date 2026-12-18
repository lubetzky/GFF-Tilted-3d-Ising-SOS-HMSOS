-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedChargeRows
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedSelection
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairAnchorRows
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedRawTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPlacement
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPhysical
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePhysicalDet
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairChargeRows
import Mathlib.Tactic

/-! # The common physical anchor of the two fast determinants -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem nestedContour_det_zero_of_bad_order {j p N : ℕ}
    (D : InfraredShellData) (h : Hist j) (b : Fin (p + p) → Fin 4) (α : Fin N → Fin 4)
    (x : Fin (p + p) → Position) (y : Fin N → Position)
    (hn : ¬ PrintedPreparedBareOrdered (m := p)
      (fun i => ((Fin.append b α i, JetMultiIndex.zero), Fin.append x y i))) :
    (jetKernelOneStepCovariance (q := p) ((chartTwoStartUnitCandidate D).pair h).value
      (fun i => chartZeroJetSite (b i) (x i))).det = 0 := by
  let g := ((chartTwoStartUnitCandidate D).pair h).value
  have hn' : ¬ ((∀ i : Fin p, (b (Fin.castAdd p i)).val % 2 = 0) ∧
      (∀ j : Fin p, (b (Fin.natAdd p j)).val % 2 ≠ 0)) := by
    intro hb
    apply hn
    simpa only [PrintedPreparedBareOrdered, Fin.append_left] using hb
  by_cases hb : ∀ i : Fin p, (b (Fin.castAdd p i)).val % 2 = 0
  · obtain ⟨k, hk⟩ := not_forall.mp (fun hw => hn' ⟨hb, hw⟩)
    have hk' : (b (Fin.natAdd p k)).val % 2 = 0 := not_not.mp hk
    refine Matrix.det_eq_zero_of_column_eq_zero k fun i => ?_
    exact chartPoint_pairing_zero_of_not_black_white D h
      (b (Fin.castAdd p i), x (Fin.castAdd p i)) (b (Fin.natAdd p k), x (Fin.natAdd p k))
      (fun hc => (by decide : (0 : ℕ) ≠ 1) (hk'.symm.trans hc.2))
  · obtain ⟨i, hi⟩ := not_forall.mp hb
    refine Matrix.det_eq_zero_of_row_eq_zero i fun k => ?_
    exact chartPoint_pairing_zero_of_not_black_white D h
      (b (Fin.castAdd p i), x (Fin.castAdd p i)) (b (Fin.natAdd p k), x (Fin.natAdd p k))
      (fun hc => hi hc.1)

/-- A fixed charge allocation on an original fast block. Each charge
carries its own physical phase multiplier and the entire determinant
is evaluated on the corresponding folded chart sites. -/
@[expose] noncomputable def printedPreparedNestedDetWeight {j p : ℕ}
    (D : InfraredShellData) (h : Hist j) (b : Fin (p + p) → Fin 4)
    (x : Fin (p + p) → Position) : ℂ :=
  (∏ i, chartConstantSiteVector (x i) (b i)) *
    (jetKernelOneStepCovariance (q := p) ((chartTwoStartUnitCandidate D).pair h).value
      (fun i => chartZeroJetSite (b i) (chartSiteCell (x i)))).det

/-- The original contour coefficient at two specified blocks of fast charge
assignments can be tested on a common physical anchor. Both determinants
retain their original occurrences. The full anchor series is summable
for each permutation. -/
theorem printedPreparedNestedContourRow_tsum_anchor
    (D : InfraredShellData) (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint)
    {d p₀ p₁ : ℕ}
    (hn : p₀ + p₀ + (p₁ + p₁ + 2 * (d + 1)) = 2 * (e.degree + 1))
    (q : Probe 2 (2 * (d + 1))) (b₀ : Fin (p₀ + p₀) → Fin 4) (b₁ : Fin (p₁ + p₁) → Fin 4) :
    let N := 2 * (d + 1)
    let M := p₀ + p₀ + (p₁ + p₁ + N)
    let h₀ : Hist 0 := fun _ => (0, 0)
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let h₁ := preparedParentCellFiniteHistory s
    let g₀ := (chartTwoStartUnitCandidate D).pair h₀
    let g₁ := (chartTwoStartUnitCandidate D).pair h₁
    let α := Fin.append b₀ (Fin.append b₁ q.color)
    let F := printedPreparedNestedContourRow (p₀ := p₀) (p₁ := p₁) g₀ g₁ D a e q
    let A (σ : Equiv.Perm (Fin (2 * (e.degree + 1)))) (t : Position) :=
      let x (i : Fin M) := t + e.sites (σ (Fin.cast hn i))
      printedPreparedNestedDetWeight (p := p₀) D h₀ b₀ (fun i => x (Fin.castAdd (p₁ + p₁ + N) i)) *
      printedPreparedNestedDetWeight (p := p₁) D h₁ b₁ (fun i => x (Fin.natAdd (p₀ + p₀) (Fin.castAdd N i))) *
      printedPreparedMixedPacket q (fun i => x (Fin.natAdd (p₀ + p₀) (Fin.natAdd (p₁ + p₁) i)))
    (∀ σ, Summable (A σ)) ∧
      (∑' x : Fin M → Position, F (fun i => ((α i, JetMultiIndex.zero), x i))) =
        e.activity a * ∑ σ, (Equiv.Perm.sign σ : ℂ) * ∑' t, A σ t := by
  classical
  intro N M h₀ s h₁ g₀ g₁ α F A
  let n := 2 * (e.degree + 1)
  let E := finCongr hn
  let a' (i : Fin n) := α (E.symm i)
  let r (i : Fin N) := Fin.natAdd (p₀ + p₀) (Fin.natAdd (p₁ + p₁) i)
  let x₀ (x : Fin M → Position) (i : Fin (p₀ + p₀)) := x (Fin.castAdd (p₁ + p₁ + N) i)
  let x₁ (x : Fin M → Position) (i : Fin (p₁ + p₁)) := x (Fin.natAdd (p₀ + p₀) (Fin.castAdd N i))
  let L₀ (x : Fin M → Position) :=
    (jetKernelOneStepCovariance (q := p₀) g₀.value
      (fun i => chartZeroJetSite (b₀ i) (x₀ x i))).det
  let L₁ (x : Fin M → Position) :=
    (jetKernelOneStepCovariance (q := p₁) g₁.value
      (fun i => chartZeroJetSite (b₁ i) (x₁ x i))).det
  let Q (x : Fin M → Position) :=
    ∏ i, (preparedParentCellProbe D q).jetValue i (q.color i, JetMultiIndex.zero) (x (r i))
  have h₀sites (i : Fin (p₀ + p₀)) :
      α (Fin.castAdd (p₁ + p₁ + N) i) = b₀ i := Fin.append_left _ _ i
  have hmid (i : Fin (p₁ + p₁ + N)) :
      α (Fin.natAdd (p₀ + p₀) i) = Fin.append b₁ q.color i := Fin.append_right _ _ i
  have h₁sites (i : Fin (p₁ + p₁)) :
      α (Fin.natAdd (p₀ + p₀) (Fin.castAdd N i)) = b₁ i :=
    (hmid _).trans (Fin.append_left _ _ i)
  have hRsites (i : Fin N) : α (r i) = q.color i :=
    (hmid _).trans (Fin.append_right _ _ i)
  have hrow (x : Fin M → Position) :
      F (fun i => ((α i, JetMultiIndex.zero), x i)) =
        (printedPreparedBareTerm a e).value M (fun i => (α i, JetMultiIndex.zero)) x *
          L₀ x * L₁ x * Q x := by
    let mid (i : Fin (p₁ + p₁ + N)) := x (Fin.natAdd (p₀ + p₀) i)
    let P₀ := PrintedPreparedBareOrdered (m := p₀) (fun i => ((α i, JetMultiIndex.zero), x i))
    let P₁ := PrintedPreparedBareOrdered (m := p₁)
      (fun i => ((Fin.append b₁ q.color i, JetMultiIndex.zero), mid i))
    let K := (printedPreparedBareTerm a e).value M (fun i => (α i, JetMultiIndex.zero)) x
    let A₀ := (jetKernelOneStepCovariance (q := p₀) g₀.value
      (fun i => ((α (Fin.castAdd (p₁ + p₁ + N) i), JetMultiIndex.zero), x₀ x i))).det
    let A₁ := (jetKernelOneStepCovariance (q := p₁) g₁.value
      (fun i => ((α (Fin.natAdd (p₀ + p₀) (Fin.castAdd N i)), JetMultiIndex.zero), x₁ x i))).det
    let V := ∏ i : Fin N, (preparedParentCellProbe D q).jetValue i
      (α (r i), JetMultiIndex.zero) (x (r i))
    change (if P₀ ∧ _ then K * A₀ * A₁ * V else 0) = K * L₀ x * L₁ x * Q x
    have hP : (fun i : Fin (p₁ + p₁ + N) =>
        ((α (Fin.natAdd (p₀ + p₀) i), JetMultiIndex.zero), mid i)) =
        (fun i => ((Fin.append b₁ q.color i, JetMultiIndex.zero), mid i)) :=
      funext fun i => by rw [hmid]
    have hA₀ : A₀ = L₀ x := by
      unfold A₀ L₀
      simp only [h₀sites] <;> rfl
    have hA₁ : A₁ = L₁ x := by
      unfold A₁ L₁
      simp only [h₁sites] <;> rfl
    have hV : V = Q x := by
      unfold V Q
      exact Finset.prod_congr rfl (fun i _ => by rw [hRsites])
    rw [hP, hA₀, hA₁, hV]
    change (if P₀ ∧ P₁ then _ else 0) = _
    split_ifs with H
    · rfl
    · by_cases htop : PrintedPreparedBareOrdered (m := p₀)
          (fun i => ((α i, JetMultiIndex.zero), x i))
      · have hinner : ¬ PrintedPreparedBareOrdered (m := p₁)
            (fun i => ((Fin.append b₁ q.color i, JetMultiIndex.zero), x (Fin.natAdd (p₀ + p₀) i))) := by
          intro h
          apply H
          exact ⟨htop, h⟩
        have he : Fin.append (x₁ x) (fun i => x (r i)) = fun i => x (Fin.natAdd (p₀ + p₀) i) := by
          funext i
          exact Fin.addCases (fun j => Fin.append_left _ _ j)
            (fun j => Fin.append_right _ _ j) i
        have hL : L₁ x = 0 := nestedContour_det_zero_of_bad_order D h₁ b₁ q.color (x₁ x) (fun i => x (r i))
          (by rw [he]; exact hinner)
        rw [hL, mul_zero, zero_mul]
      · have he : Fin.append (x₀ x) (fun i => x (Fin.natAdd (p₀ + p₀) i)) = x := by
          funext i
          exact Fin.addCases (fun j => Fin.append_left _ _ j)
            (fun j => Fin.append_right _ _ j) i
        have hL : L₀ x = 0 := nestedContour_det_zero_of_bad_order D h₀ b₀ (Fin.append b₁ q.color)
          (x₀ x) (fun i => x (Fin.natAdd (p₀ + p₀) i)) (by rw [he]; exact htop)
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
  obtain ⟨B₀, B₁, hB₀, hB₁, hb₀, hb₁⟩ := nestedContour_covariance_bound D a w z hz e p₀ p₁
  have hH (x : Fin n → Position) : ‖H x‖ ≤ B₀ * B₁ := by
    unfold H L₀ L₁
    rw [norm_mul]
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
    let U₀ (i : Fin (p₀ + p₀)) := chartConstantSiteVector (y (Fin.castAdd (p₁ + p₁ + N) i)) (b₀ i)
    let U₁ (i : Fin (p₁ + p₁)) := chartConstantSiteVector (y (Fin.natAdd (p₀ + p₀) (Fin.castAdd N i))) (b₁ i)
    let U (i : Fin N) := chartConstantSiteVector (y (r i)) (q.color i)
    have hProduct : (∏ i : Fin M, chartConstantSiteVector (y i) (α i)) =
        (∏ i, U₀ i) * ((∏ i, U₁ i) * ∏ i, U i) := by
      rw [Fin.prod_univ_add (a := p₀ + p₀), Fin.prod_univ_add (a := p₁ + p₁)]
      simp only [← h₀sites, ← h₁sites, ← hRsites, U₀, U₁, U, r]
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
      _ = (((∏ i, U₀ i) * L₀ x) * ((∏ i, U₁ i) * L₁ x)) * ((∏ i, U i) * Q x) := by ring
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
