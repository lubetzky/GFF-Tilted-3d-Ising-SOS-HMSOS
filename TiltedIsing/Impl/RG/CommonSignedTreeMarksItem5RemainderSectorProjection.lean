-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressObservation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SplitEnvelopeSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteMarkedStatement

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SpatialWord

/-! # The chronological remainder envelope in the production sector norm -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The envelope is split by field degree before taking the supremum over
the absolute source pin in each sector. The connected-cover reserve pays for
the position tree at the outgoing scale. -/
theorem item5_sum_jointSectorMass_succ_succ_le_of_relativeEnvelope
    (U : SourceWord → Raw) {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    (m : ℕ) {cap : ENNReal}
    (h : Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      r.weight (12 * κ) b s s u * ‖U p.word p.degree p.legs p.positions‖ₑ) cap) :
    (∑' n : ℕ, jointSectorMass U κ b s (n + 2) m) ≤ cap := by
  obtain ⟨B, hB, hsum⟩ := h
  rw [ENNReal.tsum_sigma' (f := B)] at hsum
  refine (ENNReal.tsum_le_tsum fun n => ?_).trans hsum
  let I (u : Pt) := Item5SourcePlacement (n + 2) m u × (Fin (n + 2) → JetLeg)
  let f (u : Pt) (p : I u) :=
    ENNReal.ofReal (‖U (List.ofFn p.1.2.val) (n + 2) p.2 p.1.1‖ *
      (b ^ (n + 2) / (n + 2).factorial) * s ^ (-engineeringDimension (n + 2) (m + 1)) *
      s ^ jetWordOrder p.2 *
      Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append p.1.1 (anchor ∘ p.1.2.val))))
  unfold jointSectorMass
  apply iSup_le
  intro u
  let E : I 0 ≃ I u :=
    Equiv.prodCongr (item5TranslateSourcePlacement (n + 2) m 0 u) (Equiv.refl _)
  calc
    _ = ∑' e : Item5PinnedSources m u, ∑' x, ∑' l, f u ((x, e), l) :=
      tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' x, ∑' e : Item5PinnedSources m u, ∑' l, f u ((x, e), l) := ENNReal.tsum_comm
    _ = ∑' p : Item5SourcePlacement (n + 2) m u, ∑' l, f u (p, l) :=
      (ENNReal.tsum_prod (f := fun x e => ∑' l, f u ((x, e), l))).symm
    _ = ∑' p : I u, f u p :=
      (ENNReal.tsum_prod (f := fun p l => f u (p, l))).symm
    _ = ∑' p : I 0, f u (E p) := (E.tsum_eq (f u)).symm
    _ ≤ ∑' p : I 0, B ⟨n, p⟩ := by
      apply ENNReal.tsum_le_tsum
      intro p
      let P := E p
      let x := Fin.append P.1.1 (anchor ∘ P.1.2.val)
      let K := ‖U (List.ofFn P.1.2.val) (n + 2) P.2 P.1.1‖
      let W := b ^ (n + 2) / (n + 2).factorial *
        s ^ (-engineeringDimension (n + 2) (m + 1)) * s ^ jetWordOrder P.2
      have htree := item5_jointPositionTreeLength_le_cover (by omega) s hs x
      have hcover : Real.exp (κ * conditionalRGPositionTreeLength s x) ≤
          Real.exp ((12 * κ) * wickSpatialLength (wickSpatialSites s x)) := by
        apply Real.exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left htree hκ).trans_eq
          (by rw [← mul_assoc, mul_comm κ 12])
      have hW : 0 ≤ W := by unfold W; positivity
      let r : Item5RelativeSourceSlot m := ⟨n, p⟩
      refine le_trans ?_ (hB u r)
      change f u P ≤ ENNReal.ofReal (W *
        Real.exp ((12 * κ) * wickSpatialLength (wickSpatialSites s x))) *
          ‖U (List.ofFn P.1.2.val) (n + 2) P.2 P.1.1‖ₑ
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hW (Real.exp_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (K * W) * Real.exp (κ * conditionalRGPositionTreeLength s x) := by
          unfold K W x
          ring
        _ ≤ (K * W) * Real.exp ((12 * κ) * wickSpatialLength (wickSpatialSites s x)) :=
          mul_le_mul_of_nonneg_left hcover (mul_nonneg (norm_nonneg _) hW)
        _ = _ := by ring

namespace Item5Observation

/-- The addressed chronological remainder for an arbitrary positive query.
All predecessor and current marks retain their chronological summand. -/
@[expose] noncomputable def addressedRemainder {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (p : Item5RemainderSlot) : Item5AddressFamily :=
  match p.word with
  | [] => .single 0
  | e :: es => addressChronological X Y j (.remainder (e, es) p.degree p.legs p.positions)

/-- Translation follows each chronological switch independently. The
underlying marked remainder transports preserve the cutoff-independent
address carrier at that switch. -/
@[expose] noncomputable def addressedRemainderTransport {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) :
    Item5RelativeOccurrenceTransport (addressedRemainder X Y j) := by
  let A := addressedRemainder X Y j
  have h (u : Pt) : Item5SlotTransport A u := by
    rintro ⟨word, n, l, x⟩
    cases word with
    | nil => exact Equiv.refl _
    | cons e es =>
      let p : Item5RemainderSlot := ⟨e :: es, n, l, x⟩
      let old (i : Option (Fin (j + 1))) :=
        i.elim X (fun k => X.replaceBefore Y k.val)
      let new (i : Option (Fin (j + 1))) :=
        X.replaceBefore Y (i.elim 0 (fun k => k.val + 1))
      let C (q : Item5RemainderSlot) (i : Option (Fin (j + 1))) :=
        ((old i).addressRemainderChange (new i) (j + 1) q).Ix
      have hAddress (q : Item5RemainderSlot) (hq : q.word ≠ []) :
          (A q).Ix = Σ i, C q i := by
        rcases q with ⟨word, n, l, x⟩
        cases word with
        | nil => exact (hq rfl).elim
        | cons e es =>
          apply congrArg (Sigma : (Option (Fin (j + 1)) → Type) → Type)
          funext i
          cases i <;> rfl
      have hp : p.word ≠ [] := List.cons_ne_nil _ _
      have hp' : (p.translateSources u).word ≠ [] := List.cons_ne_nil _ _
      exact (Equiv.cast (hAddress p hp)).trans
        ((Equiv.sigmaCongrRight fun i =>
          (old i).translateRemainderChange (new i) u (j + 1) p).trans
          (Equiv.cast (hAddress (p.translateSources u) hp').symm))
  intro m u r
  exact (h u (r.atAnchor 0)).trans
    (Equiv.cast (congrArg (fun q => (A q).Ix) (r.atAnchor_eq_translate_zero u).symm))

/-- Project the actual common-cutoff remainder occurrence bound to the
production sector norm, summed over field degrees starting at two. -/
theorem sum_finiteRemainderSector_succ_succ_le_of_occurrenceEnvelope
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ i, D.sampler.Valid D.shell (i + 1))
    (j m : ℕ) (F : Item5Cutoff) {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    {cap : ENNReal} :
    let s := infraredScale D.shell (j + 1)
    Env (item5RelativeOccurrenceRow (addressedRemainder X Y j) (addressedRemainderTransport X Y j m) F
      (fun _ _ _ => 1) (12 * κ) b s s) cap →
    (∑' n : ℕ, jointSectorMass (finiteMassKernel X Y F.1 F.2 hValid j 1)
      κ b s (n + 2) m) ≤ cap := by
  intro s h
  let A := addressedRemainder X Y j
  let T := addressedRemainderTransport X Y j
  let U := finiteMassKernel X Y F.1 F.2 hValid j 1
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  apply item5_sum_jointSectorMass_succ_succ_le_of_relativeEnvelope U hκ hb hs m
  refine (item5RelativeCutoffMass_env_of_occurrences A T F (fun _ _ _ => 1)
    (12 * κ) b s s h).of_le (fun u r => ?_) le_rfl
  let p := r.atAnchor u
  apply mul_le_mul_right
  have hp : p.word ≠ [] := by
    have hlen : p.word.length = m + 1 := List.length_ofFn
    intro hp
    rw [hp, List.length_nil] at hlen
    omega
  have hmass : ‖U p.word p.degree p.legs p.positions‖ₑ = ENNReal.ofReal ((A p).restrict F).mass := by
    generalize he : p.word = f at hp ⊢
    cases f with
    | nil => exact (hp rfl).elim
    | cons e es =>
      let o := Item5Observation.remainder (e, es) p.degree p.legs p.positions
      have hA : A p = addressChronological X Y j o := by
        unfold A addressedRemainder
        rw [he]
      rw [hA, restrict_addressChronological X Y hValid j o F]
      let E := expandChronological X Y F.1 F.2 hValid j o
      change ‖(E.mass : ℂ)‖ₑ = ENNReal.ofReal E.mass
      have hE : 0 ≤ E.mass := Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hE]
  change ‖U p.word p.degree p.legs p.positions‖ₑ ≤ (A p).cutoffMass F (fun _ _ _ => 1)
  rw [hmass]
  unfold Item5AddressFamily.cutoffMass Item5AddressFamily.restrict Item5FiniteExpansion.mass
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  simp only [mul_one, ofReal_norm]
  exact le_rfl

end Item5Observation

end TiltedIsing.Impl.RG.Packet3
