-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareRetained
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreNormalization
import Mathlib.Tactic

/-! # Charge support of an ordered unary determinant row -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem bareOrdered_packet_wrongColor (D : InfraredShellData)
    {j N : ℕ} (q : Probe j N) (i : Fin N) (α : Fin 4) (x : Position)
    (h : q.color i ≠ α) :
    (preparedParentCellProbe D q).jetValue i (α, JetMultiIndex.zero) x = 0 := by
  change (((preparedParentCellPacket D
    (if q.color i = α then q.packet i else _) α).jet JetMultiIndex.zero).value
      (jetShellSite x)) = _
  rw [ite_eq_right h]
  exact freshPacket_zero_value D j _ _ _

/-- Only the fast charges remain free in the single ordered packet.
The selected retained colours and the vanishing of nonzero-jet bare
input terms are applied inside the determinant test. -/
theorem printedPreparedBare_orderedRow_chargeSum_of_summable (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) {m N : ℕ} (q : Probe 1 N)
    (h : Summable (fun v : Fin (m + m + N) → JetLeg × Position =>
      if PrintedPreparedBareOrdered v then
        printedPreparedBareOrderedRow D a e (preparedParentCellProbe D q) 1 v else 0)) :
    let α (b : Fin (m + m) → Fin 4) := Fin.append b q.color
    let v (b : Fin (m + m) → Fin 4) (x : Fin (m + m + N) → Position) (i : Fin (m + m + N)) :=
      ((α b i, JetMultiIndex.zero), x i)
    (∑' v : Fin (m + m + N) → JetLeg × Position,
      if PrintedPreparedBareOrdered v then
        printedPreparedBareOrderedRow D a e (preparedParentCellProbe D q) 1 v else 0) =
      ∑ b : Fin (m + m) → Fin 4, ∑' x, if PrintedPreparedBareOrdered (v b x) then
        printedPreparedBareOrderedRow D a e (preparedParentCellProbe D q) 1 (v b x) else 0 := by
  intro α V
  let P := m + m + N
  let F (v : Fin P → JetLeg × Position) :=
    if PrintedPreparedBareOrdered v then
      printedPreparedBareOrderedRow D a e (preparedParentCellProbe D q) 1 v else 0
  let E : ((Fin P → JetLeg) × (Fin P → Position)) ≃ (Fin P → JetLeg × Position) :=
    ⟨fun p i => (p.1 i, p.2 i), fun p => (fun i => (p i).1, fun i => (p i).2),
      fun _ => rfl, fun _ => rfl⟩
  have hE : Summable (F ∘ E) := h.comp_injective E.injective
  change (∑' v, F v) = _
  rw [← E.tsum_eq F]
  change (∑' p, (F ∘ E) p) = _
  rw [hE.tsum_prod' hE.prod_factor, tsum_fintype]
  let L (b : Fin (m + m) → Fin 4) (i : Fin P) : JetLeg := (α b i, JetMultiIndex.zero)
  have hL : Function.Injective L := by
    intro b c hbc
    funext i
    simpa [L, α] using congrArg Prod.fst (congrFun hbc (Fin.castAdd N i))
  have hZero (l : Fin P → JetLeg) (hl : l ∉ Set.range L) (x : Fin P → Position) :
      F (E (l, x)) = 0 := by
    by_cases hj : ∀ i, (l i).2 = JetMultiIndex.zero
    · have hColor : ∃ i : Fin N, q.color i ≠ (l (Fin.natAdd (m + m) i)).1 := by
        by_contra! hom
        apply hl
        refine ⟨fun i => (l (Fin.castAdd N i)).1, funext (Fin.addCases ?_ ?_)⟩
        · intro i
          exact Prod.ext (by simp [L, α]) (hj _).symm
        · intro i
          exact Prod.ext (by simpa [L, α] using hom i) (hj _).symm
      obtain ⟨i, hi⟩ := hColor
      have hpacket : (preparedParentCellProbe D q).jetValue i
          (l (Fin.natAdd (m + m) i)) (x (Fin.natAdd (m + m) i)) = 0 := by
        rw [show l (Fin.natAdd (m + m) i) = (_, JetMultiIndex.zero) from Prod.ext rfl (hj _)]
        exact bareOrdered_packet_wrongColor D q i _ _ hi
      have hprod : (∏ j : Fin N, (preparedParentCellProbe D q).jetValue j
          (l (Fin.natAdd (m + m) j)) (x (Fin.natAdd (m + m) j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hpacket
      simp [F, E, printedPreparedBareOrderedRow, hprod]
    · have hK : (printedPreparedBareTerm a e).value P l x = 0 := by
        change (if printedBareAddress (fun i => chartCellSite (l i).1 (x i)) = e then
          (chartCellBare a).value P l x else 0) = 0
        simp [chartCellBare, hj]
      unfold F
      split_ifs
      · unfold printedPreparedBareOrderedRow
        have hv : (printedPreparedBareTerm a e).value (m + m + N)
            (fun j => (E (l, x) j).1) (fun j => (E (l, x) j).2) = 0 := hK
        rw [hv, zero_mul, zero_mul]
      · rfl
  let A (l : Fin P → JetLeg) := ∑' x : Fin P → Position, (F ∘ E) (l, x)
  change (∑ l, A l) = _
  have hsupport : Function.support A ⊆ Set.range L := by
    intro l hl
    by_contra h'
    exact hl (by simp [A, hZero l h'])
  calc
    _ = ∑ l ∈ Finset.univ.image L, A l := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => ?_)
      by_contra hne
      obtain ⟨b, rfl⟩ := hsupport hne
      exact hl (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
    _ = _ := Finset.sum_image (fun _ _ _ _ h' => hL h')

private theorem bareKernel_value_cast {n N : ℕ} (h : n = N)
    (K : JetKernel chartCellFermi) (a : Fin N → JetLeg) (x : Fin N → Position) :
    K.value n (fun i => a (Fin.cast h i)) (fun i => x (Fin.cast h i)) = K.value N a x := by
  subst N
  rfl

/-- The determinant, the retained packets and the bare charge weights
at one joint physical translation. Every permutation acts on the full
bare contour before the physical start is summed. -/
@[expose] noncomputable def printedPreparedBarePhysicalChargeSlice (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) {m p : ℕ} (q : Probe 1 (p + 1))
    (hN : m + m + (p + 1) = 2 * (e.degree + 1)) (b : Fin (m + m) → Fin 4) : ℂ :=
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let α : Fin (2 * (e.degree + 1)) → Fin 4 := fun i => Fin.append b q.color (Fin.cast hN.symm i)
    let B := fun i : Fin m => Fin.cast hN (Fin.castAdd (p + 1) (Fin.castAdd m i))
    let W := fun i : Fin m => Fin.cast hN (Fin.castAdd (p + 1) (Fin.natAdd m i))
    let R : Fin (p + 1) ↪ Fin (2 * (e.degree + 1)) :=
      ⟨fun i => Fin.cast hN (Fin.natAdd (m + m) i), fun _ _ h => by
        have h' := congrArg Fin.val h
        simp only [Fin.val_cast, Fin.val_natAdd, Nat.add_left_cancel_iff] at h'
        exact Fin.ext h'⟩
    let P (x : Fin (2 * (e.degree + 1)) → Position) :=
      (Matrix.of fun i j => g ((α (B i), JetMultiIndex.zero), x (B i))
        ((α (W j), JetMultiIndex.zero), x (W j))).det *
        ∏ i, (preparedParentCellProbe D q).jetValue i
          (α (R i), JetMultiIndex.zero) (x (R i))
    e.activity a * ∑ σ : Equiv.Perm (Fin (2 * (e.degree + 1))), (Equiv.Perm.sign σ : ℂ) *
        ∑' t : Position, P (fun i => chartSiteCell (t + e.sites (σ i))) *
          ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α i)

/-- A charge slice of the ordered unary row has the same determinant
and retained packets at both physical starts of the contour. The
spatial interchange uses the anchored bare determinant estimate. -/
theorem printedPreparedBare_orderedRow_chargePlacement (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) {m p : ℕ} (q : Probe 1 (p + 1))
    (hN : m + m + (p + 1) = 2 * (e.degree + 1)) (b : Fin (m + m) → Fin 4) :
    (∑' x : Fin (m + m + (p + 1)) → Position,
      printedPreparedBareOrderedRow D a e (preparedParentCellProbe D q) 1
        (fun i => ((Fin.append b q.color i, JetMultiIndex.zero), x i))) =
      printedPreparedBarePhysicalChargeSlice D a e q hN b := by
  unfold printedPreparedBarePhysicalChargeSlice
  let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
  let α : Fin (2 * (e.degree + 1)) → Fin 4 := fun i => Fin.append b q.color (Fin.cast hN.symm i)
  let B := fun i : Fin m => Fin.cast hN (Fin.castAdd (p + 1) (Fin.castAdd m i))
  let W := fun i : Fin m => Fin.cast hN (Fin.castAdd (p + 1) (Fin.natAdd m i))
  let R : Fin (p + 1) ↪ Fin (2 * (e.degree + 1)) :=
    ⟨fun i => Fin.cast hN (Fin.natAdd (m + m) i), fun _ _ h => by
      have h' := congrArg Fin.val h
      simp only [Fin.val_cast, Fin.val_natAdd, Nat.add_left_cancel_iff] at h'
      exact Fin.ext h'⟩
  let P (x : Fin (2 * (e.degree + 1)) → Position) :=
    (Matrix.of fun i j => g ((α (B i), JetMultiIndex.zero), x (B i))
      ((α (W j), JetMultiIndex.zero), x (W j))).det *
      ∏ i, (preparedParentCellProbe D q).jetValue i
        (α (R i), JetMultiIndex.zero) (x (R i))
  change _ = e.activity a * ∑ σ : Equiv.Perm (Fin (2 * (e.degree + 1))), (Equiv.Perm.sign σ : ℂ) *
    ∑' t : Position, P (fun i => chartSiteCell (t + e.sites (σ i))) *
      ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α i)
  have hcolour (i : Fin (p + 1)) : α (R i) = q.color i := by
    change Fin.append b q.color (Fin.cast hN.symm (Fin.cast hN (Fin.natAdd (m + m) i))) = q.color i
    simp
  have h := printedPreparedBareTerm_detPacket_tsum D a e B W R q α hcolour
  change (∑' x : Fin (2 * (e.degree + 1)) → Position,
    (printedPreparedBareTerm a e).value (2 * (e.degree + 1))
      (fun i => (α i, JetMultiIndex.zero)) x * P x) = _ at h
  rw [← h]
  let E := Equiv.arrowCongr (finCongr hN) (Equiv.refl Position)
  rw [← E.tsum_eq]
  apply tsum_congr
  intro x
  have hE (i) : E x i = x (Fin.cast hN.symm i) := by simp [E, Equiv.arrowCongr_apply]
  have hα (i : Fin (m + m + (p + 1))) : α (Fin.cast hN i) = Fin.append b q.color i := by
    simp [α]
  have hK : (printedPreparedBareTerm a e).value (m + m + (p + 1))
      (fun i => (Fin.append b q.color i, JetMultiIndex.zero)) x =
        (printedPreparedBareTerm a e).value (2 * (e.degree + 1))
          (fun i => (α i, JetMultiIndex.zero)) (E x) := by
    have hx (i : Fin (m + m + (p + 1))) : E x (Fin.cast hN i) = x i := by simp [hE]
    simpa only [hx, hα] using bareKernel_value_cast hN (printedPreparedBareTerm a e)
      (fun i => (α i, JetMultiIndex.zero)) (E x)
  rw [printedPreparedBareOrderedRow, hK]
  have hB (i : Fin m) : E x (B i) = x (Fin.castAdd (p + 1) (Fin.castAdd m i)) := by simp [hE, B]
  have hW (i : Fin m) : E x (W i) = x (Fin.castAdd (p + 1) (Fin.natAdd m i)) := by simp [hE, W]
  have hR (i : Fin (p + 1)) : E x (R i) = x (Fin.natAdd (m + m) i) := by
    change E x (Fin.cast hN (Fin.natAdd (m + m) i)) = _
    rw [hE]
    simp
  simp only [P, B, W, Equiv.Perm.one_apply,
    hcolour, hR, hB, hW, hα, Fin.append_left, Fin.append_right, mul_assoc]
  rfl

/-- The raw lower-valence unary contour sum at every receiving
valence, including two and four, on the common physical translations.
The field rescaling and the receiving subtractions can be applied to
this same tested sum. -/
theorem printedPreparedBare_sum_lowerSector_physical (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r →
      ∀ (e : BareEndpoint) (d : ℕ) (hd : d < e.degree) (q : Probe 1 (2 * (d + 1))),
      let φ := preparedParentCellProbe D q
      let m := e.degree - d
      let N := 2 * d + 2
      let hN : m + m + N = 2 * (e.degree + 1) := by dsimp [m, N]; omega
      let V (b : Fin (m + m) → Fin 4) (i : Fin (m + m + N)) :=
        ((Fin.append b q.color i, JetMultiIndex.zero), (0 : Position))
      (∑ i : PrintedPreparedBareUnarySector e d,
        ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).lowForm (2 * d) φ) =
        (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
          ∑ b : Fin (m + m) → Fin 4, if PrintedPreparedBareOrdered (V b) then
            printedPreparedBarePhysicalChargeSlice D a e (p := 2 * d + 1) q hN b else 0 := by
  obtain ⟨r, hr, H⟩ := printedPreparedBare_sum_lowerSector_lowForm D
  refine ⟨r, hr, ?_⟩
  intro a ha e d hd q φ m N hN V
  let F (v : Fin (m + m + N) → JetLeg × Position) :=
    if PrintedPreparedBareOrdered v then printedPreparedBareOrderedRow D a e φ 1 v else 0
  have hF : Summable F := (H a ha e d hd q).1 1
  have hCharge := printedPreparedBare_orderedRow_chargeSum_of_summable D a e q hF
  change (∑' v, F v) = ∑ b : Fin (m + m) → Fin 4,
    ∑' x : Fin (m + m + N) → Position, F (fun i => ((Fin.append b q.color i, JetMultiIndex.zero), x i))
    at hCharge
  have hSpace : (∑' v, F v) = ∑ b : Fin (m + m) → Fin 4,
      if PrintedPreparedBareOrdered (V b) then
        printedPreparedBarePhysicalChargeSlice D a e (p := 2 * d + 1) q hN b else 0 := by
    rw [hCharge]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (∑' x : Fin (m + m + N) → Position, if PrintedPreparedBareOrdered (V b) then
      printedPreparedBareOrderedRow D a e φ 1
        (fun i => ((Fin.append b q.color i, JetMultiIndex.zero), x i)) else 0) = _
    split_ifs with hb
    · exact printedPreparedBare_orderedRow_chargePlacement D a e q hN b
    · exact tsum_zero
  let G (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) :=
    if PrintedPreparedBareOrdered v then printedPreparedBareOrderedRow D a e φ π v else 0
  let C := ∑ b : Fin (m + m) → Fin 4, if PrintedPreparedBareOrdered (V b) then
    printedPreparedBarePhysicalChargeSlice D a e (p := 2 * d + 1) q hN b else 0
  have hPerm : (∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, G π v) =
      (N.factorial : ℂ) * ∑' v, F v :=
    printedPreparedBare_sum_retainedPermutations (m := m) D a e φ
  have hRaw := (H a ha e d hd q).2
  rw [printedPreparedBare_orderedCoefficient] at hRaw
  change _ = (pairNormalization m / ((N.factorial : ℂ)^2 * (m.factorial : ℂ)^2)) *
    ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, G π v at hRaw
  rw [hPerm, hSpace] at hRaw
  have hnf : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  refine hRaw.trans ?_
  change (pairNormalization m / ((N.factorial : ℂ)^2 * (m.factorial : ℂ)^2)) *
    ((N.factorial : ℂ) * C) = (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) * C
  field_simp

/-- The high-degree receiving fibre of a lower-valence unary contour
has a physical-placement formula on one bare interval. The fast charge
sum is outside a full determinant, and the phase weights of the contour
and retained packets are evaluated at the same physical start. -/
theorem printedPreparedShellOneBareFibre_hasSum_physicalHigh (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r →
      ∀ (e : BareEndpoint) (d : ℕ) (hd : d < e.degree), 2 ≤ d → ∀ (q : Probe 1 (2 * (d + 1))),
      let S := printedPreparedShellOneSeed D a z
      let τ : ShellTree 0 := ⟨0, fun _ => e⟩
      let φ := preparedParentCellProbe D q
      let m := e.degree - d
      let N := 2 * d + 2
      let hN : m + m + N = 2 * (e.degree + 1) := by dsimp [m, N]; omega
      let V (b : Fin (m + m) → Fin 4) (i : Fin (m + m + N)) :=
        ((Fin.append b q.color i, JetMultiIndex.zero), (0 : Position))
      HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
        (S.term i.val).lowForm (2 * d) φ)
        (rescaleEven z d * (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
          ∑ b : Fin (m + m) → Fin 4, if PrintedPreparedBareOrdered (V b) then
            printedPreparedBarePhysicalChargeSlice D a e (p := 2 * d + 1) q hN b else 0) := by
  obtain ⟨r, hr, H⟩ := printedPreparedBare_sum_lowerSector_physical D
  refine ⟨r, hr, ?_⟩
  intro a z ha e d hd hHigh q S τ φ m N hN V
  have h := printedPreparedShellOneBareFibre_hasSum_lowerHighSector D a z e d hd hHigh q
  change HasSum _ (∑ i : PrintedPreparedBareUnarySector e d, rescaleEven z d *
    ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).lowForm (2 * d) φ) at h
  rw [← Finset.mul_sum, H a ha e d hd q] at h
  simpa only [mul_assoc] using h

end TiltedIsing.Impl.Reference.GMT17Printed
