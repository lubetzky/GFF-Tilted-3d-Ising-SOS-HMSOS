-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionEnvelopeAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimTransport

/-! # Production field convergence from the common occurrence envelopes -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Restore an unmarked Wick occurrence at an absolute positive source
pin, using the earlier remainder transport in every allocated child. -/
@[expose] noncomputable def fieldRowsTransport (B : Item5PrimitivePrefix D) (j : ℕ) :
    Item5RelativeOccurrenceTransport (fun p => B.addressFieldRows j p (B.addressRemainder j)) :=
  fun _ u r =>
    (B.translateFieldRows j u (B.translateRemainder u j) (r.atAnchor 0)).trans
      (Equiv.cast (congrArg (fun p => (B.addressFieldRows j p (B.addressRemainder j)).Ix)
        (r.atAnchor_eq_translate_zero u).symm))

/-- A uniform weighted occurrence envelope bounds the unweighted Wick
cutoff mass at any fixed nonempty source word, retained labels and field
positions. The full weighted estimate stays uniform in the anchor. -/
theorem exists_fieldRows_cutoffMass_le_of_occurrenceEnvelope
    (B : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord)
    {n : ℕ} (l : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt)
    {κ b s t τ : ℝ} (hb : 0 < b) (ht : 0 < t) (hτ : 0 ≤ τ)
    {cap : ENNReal} (hcap : cap < ⊤)
    (hE : ∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow
      (fun p => B.addressFieldRows j p (B.addressRemainder j))
      (B.fieldRowsTransport j e.2.length) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t) cap) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨e.1 :: e.2, n + 2, l, x⟩ (B.addressRemainder j)).cutoffMass F
        (fun _ _ _ => 1) ≤ K := by
  let m := e.2.length
  let u := anchor e.1
  let f : SourceWord := e.1 :: e.2
  let p : Item5SourcePlacement (n + 2) m u := (x, ⟨f.get, rfl⟩)
  let E := item5TranslateSourcePlacement (n + 2) m 0 u
  let r : Item5RelativeSourceSlot m := ⟨n, E.symm p, l⟩
  let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  let A (p : Item5RemainderSlot) := B.addressFieldRows j p (B.addressRemainder j)
  have hr : r.atAnchor u = ⟨f, n + 2, l, x⟩ := by
    change (⟨List.ofFn (E (E.symm p)).2.val, n + 2, l, (E (E.symm p)).1⟩ :
      Item5RemainderSlot) = _
    rw [E.apply_symm_apply]
    exact congrArg (fun f => (⟨f, n + 2, l, x⟩ : Item5RemainderSlot)) (List.ofFn_get _)
  let W := r.weight κ b s t u
  have hW : W ≠ 0 := r.weight_ne_zero κ b s t hb ht u
  refine ⟨cap / W, ENNReal.div_lt_top hcap.ne hW, fun F => ?_⟩
  have hw (tags lines edges) : 1 ≤ w tags lines edges := by
    simp only [w, Item5AddressFamily.allSegmentsWeight, ite_eq_left trivial]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hτ
      (add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))))
  have hmass := item5RelativeCutoffMass_env_of_occurrences A (B.fieldRowsTransport j)
    F w κ b s t (hE F)
  have hrow : W * (A (r.atAnchor u)).cutoffMass F w ≤ cap :=
    (ENNReal.le_tsum r).trans (hmass.tsum_le u)
  rw [hr] at hrow
  refine (show (A ⟨f, n + 2, l, x⟩).cutoffMass F (fun _ _ _ => 1) ≤
      (A ⟨f, n + 2, l, x⟩).cutoffMass F w from ?_).trans ?_
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_right (hw _ _ _) _
  · refine (ENNReal.le_div_iff_mul_le (Or.inl hW) (Or.inl (r.weight_ne_top κ b s t u))).mpr ?_
    rw [mul_comm]
    exact hrow

/-- The same field-row envelope used in the marked-mass induction
supplies the domination for the moving field color series. The earlier
positive envelopes also pass to the production child coefficients. -/
theorem tendsto_field_and_hasSum_of_occurrenceEnvelopes
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ} (l : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt)
    {κ b c₁ cΓ R τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hS : D.loc = .sine → j ≠ 0 →
      Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R))
    (hordinary : ∀ k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y)))
    (hsource : ∀ f k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y)))
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤)
    (C : ℕ → ENNReal) (hC : ∀ m < (e.1 :: e.2).length, C m < ⊤)
    (hE : ∀ m < (e.1 :: e.2).length, ∀ F : Item5Cutoff,
      Env (item5RelativeOccurrenceRow (B.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder B j m) F
        (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b
        (infraredScale D.shell j) (infraredScale D.shell j)) (C m))
    {cap : ENNReal} (hcap : cap < ⊤)
    (hrows : ∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow
      (fun p => B.addressFieldRows j p (B.addressRemainder j))
      (B.fieldRowsTransport j e.2.length) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b
      (infraredScale D.shell j) (infraredScale D.shell (j + 1))) cap) :
    let H : Hist j := fun i => B.history i.val
    let V (F : Item5Cutoff) := B.centeredPrefix F.1 j
    let U := B.sourcePrepared j
    let g := B.paired j
    let f := e.1 :: e.2
    let J := orderedField g U f (n + 2) l x
    Tendsto (fun F => (V F).field H (B.source j) (F.1.lattice j) g f (n + 2) l x)
      Item5Cutoff.exhaustion (𝓝 J) ∧
      HasSum (fun d : Item5FieldColor (n + 2) => d.productionCoefficient g U f l x)
        (J - U f (n + 2) l x) := by
  have ht : 0 < infraredScale D.shell (j + 1) := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨K, hK, hmass⟩ :=
    B.exists_fieldRows_cutoffMass_le_of_occurrenceEnvelope j e l x hb ht hτ hcap hrows
  exact B.tendsto_field_and_hasSum_of_remainderEnvelopes hValid j e l x hκ hb hS
    hK hmass hordinary hsource hO C hC
    (fun m hm => B.relativeRemainder_env_exhaustion_of_occurrences j m hValid
      (D.item5PositiveAddressTransport.remainder B j) κ b
      (infraredScale D.shell j) (infraredScale D.shell j) hτ (hE m hm))

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

/-- At orders at least two, the moving field limits give the production
remainder comparison on the actual chronological occurrences. The
two sides use their predecessor and current field occurrence envelopes
directly, with the marked sector mass at the outgoing scale. -/
theorem hasSum_higherRemainder_of_occurrenceEnvelopes
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j m n : ℕ) (p : Fin (m + 2) → CoefficientRgEdge)
    (l : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt)
    {κ b τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ) {cap : ENNReal} (hcap : cap < ⊤) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let e : PosWord := (p 0, List.ofFn (p ∘ Fin.succ))
    let o := Item5Observation.remainder e (n + 2) l x
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    (∀ F : Item5Cutoff, (∑' k, jointSectorMass
      (finiteMassKernel X Y F.1 F.2 hValid j 1) κ b t k (m + 1)) ≤ cap) →
    (∀ B ∈ ({X, Y} : Set (Item5PrimitivePrefix D)),
      (D.loc = .sine → j ≠ 0 → ∃ c₁ cΓ R, Nonempty (SineBranchShellControl (B.paired j) κ s c₁ cΓ R)) ∧
      (∀ k a y, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y))) ∧
      (∀ f k a y, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
        Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y))) ∧
      wickJoinedNormAt (B.ordinaryRemainder j) κ b s < ⊤ ∧
      (∃ C : ℕ → ENNReal, (∀ r < m + 2, C r < ⊤) ∧
        ∀ r < m + 2, ∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow (B.addressRemainder j)
          (D.item5PositiveAddressTransport.remainder B j r) F w κ b s s) (C r)) ∧
      ∃ K : ENNReal, K < ⊤ ∧ ∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow
        (fun p => B.addressFieldRows j p (B.addressRemainder j))
        (B.fieldRowsTransport j (m + 1)) F w κ b s t) K) →
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro s t e o w hmarked hside A
  have hlen : e.2.length = m + 1 := List.length_ofFn
  have horder : (e.1 :: e.2).length = m + 2 :=
    congrArg Nat.succ hlen
  have he : e.2 ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; omega)
  have hone (B : Item5PrimitivePrefix D) (hB : B ∈ ({X, Y} : Set (Item5PrimitivePrefix D))) :
      Tendsto (fun F : Item5Cutoff => finite B F.1 F.2 j o)
        Item5Cutoff.exhaustion (𝓝 (production B j o)) := by
    obtain ⟨hS, ho, hs, hO, ⟨C, hC, hE⟩, K, hK, hrows⟩ := hside B hB
    have hrows' (F : Item5Cutoff) : Env (item5RelativeOccurrenceRow
        (fun p => B.addressFieldRows j p (B.addressRemainder j))
        (B.fieldRowsTransport j e.2.length) F w κ b s t) K := by
      rw [hlen]
      exact hrows F
    apply tendsto_finiteRemainder_of_fieldLimit B j e he (n + 2) l x
    by_cases hreg : D.loc = .taylor ∨ j = 0
    · have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
      obtain ⟨K', hK', hmass⟩ :=
        B.exists_fieldRows_cutoffMass_le_of_occurrenceEnvelope j e l x hb ht hτ hK hrows'
      exact (B.tendsto_field_and_hasSum_regular_of_cutoffMass hValid j e l x hreg hK' hmass ho hs).1
    · have hloc : D.loc = .sine := by
        cases hD : D.loc
        · exact (hreg (Or.inl hD)).elim
        · rfl
      have hj : j ≠ 0 := fun h => hreg (Or.inr h)
      obtain ⟨c₁, cΓ, R, S⟩ := hS hloc hj
      exact (B.tendsto_field_and_hasSum_of_occurrenceEnvelopes hValid j e l x hκ hb hτ
        (fun _ _ => S) ho hs hO C (fun r hr => hC r (horder ▸ hr))
        (fun r hr => hE r (horder ▸ hr)) hK hrows').1
  exact hasSum_remainder_of_finiteMass_and_limits X Y hValid j (m + 1) (n + 2) p l x κ b hb
    hcap hmarked ((hone Y (Set.mem_insert_of_mem _ rfl)).sub (hone X (Set.mem_insert _ _)))

end TiltedIsing.Impl.RG.Packet3.Item5Observation
