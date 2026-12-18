-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryRouting
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryCrossPackets
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledRetained
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryCrossed
import Mathlib.Tactic

/-! # Restore both physical starts in each matching of the fresh binary row -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG

private noncomputable def freshBinary_incomingPacket {j : ℕ} (hj : 1 ≤ j)
    (p : Packet (j + 1)) : Packet j :=
  ⟨p.density, p.smooth, fun k hk h0 => by
    have h := p.supported hk
    apply h
    rcases j with _ | j
    · omega
    · change GMT17NativeShell.cutoff (j + 1) k = 0 at h0
      change GMT17NativeShell.cutoff (j + 1 + 1) k = 0
      have hNext := cutoff_mul_next (j + 1) k
      rw [h0, zero_mul] at hNext
      exact hNext.symm⟩

private theorem freshBinary_cellPacket_at_physical
    (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (p : Packet j) (α : Fin 4) (x : Position) :
    (preparedParentCellPacket D p α).value (preparedParentChargeCellSite α x) =
      packetAt p (x - chartCellSite α 0) := by
  let γ := chartFirstMajorana (infraredLabelFlavor α)
  have hc : chartMajoranaInverseEntry γ α = 1 / 2 := by
    fin_cases α <;> norm_num [γ, chartFirstMajorana, infraredLabelFlavor,
      chartMajoranaInverseEntry, chartMajoranaEntry]
  have h := preparedParentChargePacket_at_real_cell D hj p γ α x
  dsimp only at h
  rw [preparedParentChargePacket_at, hc] at h
  rw [chargeCellSite_eq]
  exact (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) h).symm

private theorem freshBinary_retained_at_physical (D : InfraredShellData) {j n : ℕ}
    (hj : 1 ≤ j) (q : Probe j n) (i : Fin n) (α : Fin 4) (x : Position) :
    preparedParentRestoredCellFieldTest D q 0 i (preparedParentPhysicalCharge α x) =
      if q.color i = α then packetAt (q.packet i) (x - chartCellSite α 0) else 0 := by
  rw [restoredCellFieldTest_charge]
  by_cases h : q.color i = α
  · rw [h]
    simpa only [ite_true, one_mul] using freshBinary_cellPacket_at_physical D hj (q.packet i) α x
  · simp [h, show α ≠ q.color i from Ne.symm h]

/-- Restoring an original charge at an even physical vertex gives
its own chart packet at the integer black position or at the
shifted white position. -/
theorem printedPreparedFreshBinary_retained_at_even (D : InfraredShellData) {j n : ℕ}
    (hj : 1 ≤ j) (q : Probe j n) (i : Fin n) (α : Fin 4) (t : Position) :
    preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentPhysicalCharge α (chartCellDisplacement t)) =
      (preparedParentCellProbe D q i α).value
        (jetShellSite t + if α.val % 2 = 0 then 0 else preparedParentCarryWhiteOffset) := by
  rw [freshBinary_retained_at_physical D hj]
  have h := cellPacket_at_evenStart D hj
    (if q.color i = α then q.packet i else ⟨0, contDiff_const, by simp⟩) α t
  change _ = _ at h
  rw [show (preparedParentCellProbe D q i α).value _ = _ from h]
  split_ifs <;> simp [packetAt]

private theorem freshBinary_retained_card {d : ℕ}
    (S : PrintedPreparedFreshBinarySector d) (π : Equiv.Perm (Fin S.val.external))
    (σ : Equiv.Perm (Fin S.val.pairs)) (ρ : Fin 2 → Equiv.Perm (Fin 4)) :
    let A := S.val
    let E := printedPreparedFreshBinarySlots S ρ
    let b (k : Fin A.pairs) := E (Fin.castAdd A.external (Fin.castAdd A.pairs (σ k)))
    let w (k : Fin A.pairs) := E (Fin.castAdd A.external (Fin.natAdd A.pairs k))
    let r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot :=
      (S.retainedEmbedding π).trans (Equiv.sigmaCongrRight ρ).toEmbedding
    (∀ k, (b k).1 ≠ (w k).1) →
      ∀ i : Fin 2, A.pairs + Fintype.card {k // (r k).1 = i} = 4 := by
  intro A E b w r hcross i
  let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
    finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
  let D (v : PrintedFreshBinarySlot) := if v.1 = i then (1 : ℕ) else 0
  have hD : (∑ v : PrintedFreshBinarySlot, D v) = 4 := by
    rw [Fintype.sum_sigma]
    fin_cases i <;> simp [D, Fin.sum_univ_two] <;> exact Fintype.card_fin 4
  have hOwner (k : Fin A.external) :
      E (Fin.natAdd (A.pairs + A.pairs) k) = r (c (π k)) := by
    change E (Fin.natAdd (A.pairs + A.pairs) k) =
      E (Fin.natAdd (A.pairs + A.pairs) (π.symm (c.symm (c (π k)))))
    simp only [Equiv.symm_apply_apply]
  have hEnds (k : Fin A.pairs) : D (b k) + D (w k) = 1 := by
    have hcases : ∀ (i b w : Fin 2), b ≠ w →
        (if b = i then (1 : ℕ) else 0) + (if w = i then 1 else 0) = 1 := by decide
    exact hcases i _ _ (hcross k)
  have hs (k : Fin A.pairs) :
      D (E (Fin.castAdd A.external (Fin.castAdd A.pairs (σ k)))) = D (b k) := rfl
  have hBlack := Equiv.sum_comp σ (fun k : Fin A.pairs =>
    D (E (Fin.castAdd A.external (Fin.castAdd A.pairs k))))
  simp only [hs] at hBlack
  have hr : ∑ k, D (r k) = Fintype.card {k // (r k).1 = i} := by
    simp [D, Finset.sum_boole, Fintype.card_subtype]
  calc
    _ = ((∑ k, D (b k)) + ∑ k, D (w k)) + ∑ k, D (r k) := by
      rw [← Finset.sum_add_distrib, hr]
      simp only [hEnds, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id]
    _ = ∑ k : Fin (A.pairs + A.pairs + A.external), D (E k) := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add, ← hBlack]
      simp only [w, hOwner]
      exact congrArg (fun t : ℕ =>
        ((∑ k, D (b k)) + ∑ k : Fin A.pairs, D (E (Fin.castAdd A.external (Fin.natAdd A.pairs k)))) + t)
        ((π.trans c).sum_comp (fun k => D (r k))).symm
    _ = 4 := (E.sum_comp D).trans hD

/-- In each actual signed fast matching, the printed anchor sum over
both physical vertices is four times its restriction to two even
starts. In a nonzero matching each cross line uses one incidence at
each vertex, leaving the same positive number of indexed packets
there. Each incoming shell contributes at most four incident factors
to either checkerboard character test. -/
theorem printedPreparedFreshBinary_matching_evenStarts
    (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    {d : ℕ} (q : Probe (j + 1) (2 * (d + 1))) (S : PrintedPreparedFreshBinarySector d)
    (π : Equiv.Perm (Fin S.val.external)) (σ : Equiv.Perm (Fin S.val.pairs))
    (ρ : Fin 2 → Equiv.Perm (Fin 4))
    (hm : S.originalBlack = (fun b => b.2.val % 2 == 0) ∘ Equiv.sigmaCongrRight ρ) :
    let A := S.val
    let E := printedPreparedFreshBinarySlots S ρ
    let b (k : Fin A.pairs) := E (Fin.castAdd A.external (Fin.castAdd A.pairs (σ k)))
    let w (k : Fin A.pairs) := E (Fin.castAdd A.external (Fin.natAdd A.pairs k))
    let r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot :=
      (S.retainedEmbedding π).trans (Equiv.sigmaCongrRight ρ).toEmbedding
    let F (x : Position × Position) :=
      let t : Fin 2 → Position := ![x.1, x.2]
      (∏ k, chartChargeFourierLine j z (b k).2 (w k).2 (t (b k).1) (t (w k).1)) *
        ∏ k, preparedParentRestoredCellFieldTest D q 0 k
          (preparedParentPhysicalCharge (r k).2 (t (r k).1))
    Summable F ∧ (∑' x, F x) = 4 * ∑' u : Position × Position,
      F (chartCellDisplacement u.1, chartCellDisplacement u.2) := by
  intro A E b w r F
  let good := ∀ k, infraredLabelFlavor (b k).2 = infraredLabelFlavor (w k).2 ∧ (b k).1 ≠ (w k).1
  have hb (k) : (b k).2.val % 2 = 0 :=
    (printedPreparedFreshBinary_slots_roles S ρ π hm).1 (σ k)
  have hw (k) : (w k).2.val % 2 = 1 :=
    (printedPreparedFreshBinary_slots_roles S ρ π hm).2.1 k
  have hfast (t : Fin 2 → Position) := printedPreparedFreshBinary_fastProduct_eq_directed j hj z hz t b w hb hw
  by_cases hg : good
  swap
  · have h0 (x) : F x = 0 := by
      simp only [F, hfast, show ¬(∀ k, infraredLabelFlavor (b k).2 =
        infraredLabelFlavor (w k).2 ∧ (b k).1 ≠ (w k).1) from hg, ite_false, zero_mul]
    rw [show F = fun _ => 0 from funext h0]
    simp
  have hCounts := freshBinary_retained_card S π σ ρ (fun k => (hg k).2)
  let m := A.pairs
  have hm' : m ≤ 3 := by
    have hn := A.total_degree
    have hdegree (i : Fin 2) : A.degree i = 2 := congrFun S.property.1 i
    simp only [hdegree, Fin.sum_univ_two] at hn
    have he := S.property.2
    change A.external = 2 * d + 2 at he
    change 8 = m + m + A.external at hn
    omega
  let n := 3 - m
  have hdeg : m + (n + 1) = 4 := by omega
  let owner (k : Fin (2 * (d + 1))) := (r k).1
  let I (i : Fin 2) := {k // owner k = i}
  let Eret (i : Fin 2) : Fin (n + 1) ≃ I i :=
    (Fintype.equivFinOfCardEq (show Fintype.card (I i) = n + 1 from by
      have hcount := hCounts i
      change m + Fintype.card (I i) = 4 at hcount
      omega)).symm
  let p (k : Fin (2 * (d + 1))) : Packet j := freshBinary_incomingPacket hj
    (if q.color k = (r k).2 then q.packet k else ⟨0, contDiff_const, by simp⟩)
  let u (k : Fin (2 * (d + 1))) := -chartCellSite (r k).2 0
  let line (k : Fin m) := printedPreparedFreshBinaryDirectedPacket j hj z hz (b k)
  let a (k : Fin (n + 1)) := p (Eret 0 k).val
  let a' (k : Fin (n + 1)) := p (Eret 1 k).val
  let s (k : Fin (n + 1)) := u (Eret 0 k).val
  let s' (k : Fin (n + 1)) := u (Eret 1 k).val
  let H (xy : Position × Position) :=
    (∏ k, packetAt (line k) (xy.1 - xy.2)) *
      (∏ k, packetAt (a k) (s k + xy.1)) * (∏ k, packetAt (a' k) (s' k + xy.2))
  have hF (x : Position × Position) : F x = (2 : ℂ) ^ m * H x := by
    let t : Fin 2 → Position := ![x.1, x.2]
    have hr (k : Fin (2 * (d + 1))) :
        preparedParentRestoredCellFieldTest D q 0 k (preparedParentPhysicalCharge (r k).2 (t (owner k))) =
          packetAt (p k) (u k + t (owner k)) := by
      erw [freshBinary_retained_at_physical D (by omega : 1 ≤ j + 1)]
      rw [show u k + t (owner k) = t (owner k) - chartCellSite (r k).2 0 by
        simp only [u, sub_eq_add_neg]; exact add_comm _ _]
      by_cases hcol : q.color k = (r k).2
      · simp only [p, ite_eq_left hcol]
        exact Eq.refl _
      · simp [p, ite_eq_right hcol, freshBinary_incomingPacket, packetAt]
    have hProd : (∏ k, packetAt (p k) (u k + t (owner k))) =
        (∏ k, packetAt (a k) (s k + x.1)) * (∏ k, packetAt (a' k) (s' k + x.2)) := by
      rw [← (Equiv.sigmaFiberEquiv owner).prod_comp (fun k => packetAt (p k) (u k + t (owner k)))]
      rw [Fintype.prod_sigma, Fin.prod_univ_two]
      have hFibre (i : Fin 2) :
          (∏ y : I i, packetAt (p ((Equiv.sigmaFiberEquiv owner) ⟨i, y⟩))
            (u ((Equiv.sigmaFiberEquiv owner) ⟨i, y⟩) +
              t (owner ((Equiv.sigmaFiberEquiv owner) ⟨i, y⟩)))) =
          ∏ k : Fin (n + 1), packetAt (p (Eret i k).val) (u (Eret i k).val + t i) := by
        calc
          _ = ∏ y : I i, packetAt (p y.val) (u y.val + t i) := by
            apply Finset.prod_congr rfl
            intro y _
            change packetAt (p y.val) (u y.val + t (owner y.val)) = _
            rw [y.property]
          _ = _ := ((Eret i).prod_comp (fun y => packetAt (p y.val) (u y.val + t i))).symm
      exact congrArg₂ (· * ·) (hFibre 0) (hFibre 1)
    change (∏ k, chartChargeFourierLine j z (b k).2 (w k).2 (t (b k).1) (t (w k).1)) *
      (∏ k, preparedParentRestoredCellFieldTest D q 0 k
        (preparedParentPhysicalCharge (r k).2 (t (owner k)))) = _
    rw [hfast]
    change (if good then _ else _) * _ = _
    rw [ite_eq_left hg]
    simp_rw [hr]
    rw [hProd]
    change ((2 : ℂ) ^ m * ∏ i, packetAt (line i) (x.1 - x.2)) *
      ((∏ i, packetAt (a i) (s i + x.1)) * ∏ i, packetAt (a' i) (s' i + x.2)) =
      (2 : ℂ) ^ m * H x
    simp only [H, mul_assoc]
  have hH := printedPreparedFreshBinary_packetAnchors_tsum_eq_four_even hj hdeg line a a' s s'
  change Summable (fun x => ‖H x‖) ∧
    (∑' x, H x) = 4 * ∑' x : Position × Position,
      H (chartCellDisplacement x.1, chartCellDisplacement x.2) at hH
  refine ⟨(hH.1.of_norm.mul_left _).congr (fun x => (hF x).symm), ?_⟩
  simp_rw [hF, tsum_mul_left]
  rw [hH.2]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
