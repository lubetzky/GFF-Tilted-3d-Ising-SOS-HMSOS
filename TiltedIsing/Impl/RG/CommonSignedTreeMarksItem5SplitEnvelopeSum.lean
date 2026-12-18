-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SplitTaggedCutoff

/-! # Relative placements for summing the two-source Wick split -/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Spread the sum over recursive occurrences within each relative query.
The same relative majorant works at every anchor, with the original
weight and cutoff applied to each selected occurrence. -/
theorem item5RelativeCutoffMass_env_of_occurrences {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5RelativeOccurrenceTransport A)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) {cap : ENNReal}
    (h : Env (item5RelativeOccurrenceRow A (T m) F w κ b s t) cap) :
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      r.weight κ b s t u * (A (r.atAnchor u)).cutoffMass F w) cap := by
  classical
  obtain ⟨B, hB, hsum⟩ := h
  refine ⟨fun r => ∑' i, B ⟨r, i⟩, ?_, (ENNReal.tsum_sigma' B).symm.trans_le hsum⟩
  intro u r
  let C := A (r.atAnchor u)
  let f (i : C.Ix) := r.weight κ b s t u * (‖C.coefficient i‖ₑ *
    w (C.ordinaryEndpoints i) (C.wickLinks i) (C.endpointLinks i))
  calc
    _ = ∑ i ∈ C.select F, f i := Finset.mul_sum ..
    _ = ∑ i ∈ C.select F, if i ∈ C.select F then f i else 0 :=
      Finset.sum_congr rfl fun _ hi => (ite_eq_left hi).symm
    _ ≤ ∑' i : C.Ix, if i ∈ C.select F then f i else 0 := ENNReal.sum_le_tsum _
    _ = ∑' i, item5RelativeOccurrenceRow A (T m) F w κ b s t u ⟨r, i⟩ :=
      ((T m u r).tsum_eq (fun i => if i ∈ C.select F then f i else 0)).symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun i => hB u ⟨r, i⟩

/-- Assign the first ordered source to child zero and the second to
child one. Both sources keep their edge directions and occurrence slots. -/
def item5TwoSourcePlacement {n₀ n₁ : ℕ} (u : Pt) :
    (((Fin n₀ → Pt) × (Fin n₁ → Pt)) × Item5PinnedSources 1 u) ≃
      Item5SourcePlacement n₀ 0 u × ((Fin n₁ → Pt) × (Fin 1 → CoefficientRgEdge)) where
  toFun p := ((p.1.1, ⟨fun _ => p.2.val 0, p.2.property⟩), p.1.2, fun _ => p.2.val 1)
  invFun p := ((p.1.1, p.2.1), ⟨![p.1.2.val 0, p.2.2 0], p.1.2.property⟩)
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext (funext ?_))
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  right_inv p := by
    refine Prod.ext (Prod.ext rfl (Subtype.ext (funext ?_))) (Prod.ext rfl (funext ?_))
    · intro i
      rw [Fin.eq_zero i]
      rfl
    · intro i
      rw [Fin.eq_zero i]
      rfl

/-- Exchange the two absolute source placements of a complete Wick
configuration for the integrated line displacement and the two child
placements relative to their own source pins. Splitting the field word
uses its original occurrence family, so repeated positions do not
identify two field slots. -/
noncomputable def item5TwoSourceWickPlacement {N : ℕ}
    (a : GaussianOccurrenceFamily (Fin 2) N) (i : Fin (a.words 0).length)
    (k : Fin (a.words 1).length) (u : Pt) :
    ((Fin N → Pt) × Item5PinnedSources 1 u) ≃
      Pt × Item5SourcePlacement (a.words 0).length 0 0 ×
        Item5SourcePlacement (a.words 1).length 0 0 :=
  (Equiv.prodCongr ((jetKernelOneStepWordEquiv a Pt).trans (piFinTwoEquiv _))
      (Equiv.refl _)).trans
    ((item5TwoSourcePlacement u).trans (item5SplitSourcePlacement i k u))

/-- The free source in the reassembled complete Wick configuration is
read at the far contracted field minus its relative field offset. -/
theorem item5TwoSourceWickPlacement_farAnchor {N : ℕ}
    (a : GaussianOccurrenceFamily (Fin 2) N) (i : Fin (a.words 0).length)
    (k : Fin (a.words 1).length) (u d : Pt)
    (v : Item5SourcePlacement (a.words 0).length 0 0)
    (w : Item5SourcePlacement (a.words 1).length 0 0) :
    anchor (((item5TwoSourceWickPlacement a i k u).symm (d, v, w)).2.val 1) =
      u + v.1 i + d - w.1 k :=
  item5SplitSourcePlacement_farAnchor i k u d v w

/-- The outgoing engineering factor in the two-bilinear split pays for
the full weighted line integral, in the displacement from the near
contracted field to the far one. Both legs here have zero jet order. -/
theorem item5_twoSourceLine_outgoing_le_of_shell {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (l m : JetLeg)
    (hl : l.2.order = 0) (hm : m.2.order = 0) :
    (∑' d : Pt, ENNReal.ofReal (s / 2) *
      ENNReal.ofReal (‖g.value (l, 0) (m, d)‖ * jetKernelOneStepLineWeight κ s (-d))) ≤
      ENNReal.ofReal (c₁ / 2) := by
  have hg := (jetKernelOneStep_pair_row_sum g.value g.translate κ s _
      l m 0 0 (S.line_summable l m) (S.line_bound l m)).2
  simp only [zero_add, zero_sub, hl, hm, add_zero, pow_zero, mul_one] at hg
  let f (d : Pt) := ‖g.value (l, 0) (m, d)‖ * jetKernelOneStepLineWeight κ s (-d)
  have hpos (d : Pt) : 0 ≤ f d := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hpos hg.1]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hg.2) (ENNReal.ofReal (s / 2))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (div_nonneg S.scale_pos.le (by norm_num))]
  congr 1
  field_simp [S.scale_pos.ne']

namespace Item5CenteredAddress

open Classical

variable {D : KernelChart} {q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin 2) (q + q + n)} {e : SourceWord}

/-- The test allocation in the original Wick address type.
The two sources may coincide, and the mark is in child zero. -/
noncomputable def inheritedSplitAt (h : ChannelIx a) (e : Fin 2 → CoefficientRgEdge)
    (z : Fin (q + q + n) → JetLeg × Pt) : Item5CenteredAddress a (List.ofFn e) :=
  ⟨Fin.cast List.length_ofFn, h, z ∘ Fin.castAdd n, fun _ _ => .regular, .inl 0⟩

/-- The complete label retains both ordered sources at their respective
children, including when the two edge coefficients are equal. -/
theorem inheritedSplitAt_subword (h : ChannelIx a) (e : Fin 2 → CoefficientRgEdge)
    (z : Fin (q + q + n) → JetLeg × Pt) (i : Fin 2) :
    subword (List.ofFn e) (inheritedSplitAt h e z).1 i = [e i] := by
  have hword : ∀ k : Fin 2, subword (List.ofFn e) (inheritedSplitAt h e z).1 k = [e k] :=
    Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  exact hword i

/-- Move the sum of one complete two-source Wick label on the actual
mixed cutoff to relative child positions and the joining displacement.
Only the parent selection is tested on the absolute configuration. -/
theorem tsum_inheritedSplitCutoff_eq_relative (h : ChannelIx a)
    (i : Fin (a.words 0).length) (k : Fin (a.words 1).length) (u : Pt)
    (α : Fin (q + q + n) → JetLeg) (X Y : Item5PrimitivePrefix D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 2) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (F : Item5Cutoff) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let row (v : (Fin (q + q + n) → Pt) × Item5PinnedSources 1 u) :=
      let e := List.ofFn v.2.val
      let l := α ∘ Fin.natAdd (q + q)
      let x := v.1 ∘ Fin.natAdd (q + q)
      let addr := inheritedSplitAt h v.2.val (fun l => (α l, v.1 l))
      if addr ∈ window (a := a) (e := e) ((F.1.lattice j).internalAt x q)
          (Item5CenteredState.selection D j) then
        ENNReal.ofReal (b ^ n / n.factorial * t ^ (-engineeringDimension n 2) *
          t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength
            (wickSpatialSites s (Fin.append x (anchor ∘ v.2.val))))) *
          (addr.addressChildren (D := D) H H Γ Γ mask g g l x
            (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w
      else 0
    (∑' v, row v) = ∑' p, row ((item5TwoSourceWickPlacement a i k u).symm p) := by
  intro s t w row
  exact ((item5TwoSourceWickPlacement a i k u).symm.tsum_eq row).symm

/-- In the positive untouched child, the local request contributes only
when the empty tag list is allowed. Its other term uses the preceding
remainder at the original request, with the incoming normalization once. -/
theorem cutoffMass_sourceSplit_right_eq (addr : Item5CenteredAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 2) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hi : addr.2.2.2.2 = .inl 0) :
    let slot := addr.childSlot l x 1
    let comp := addr.2.2.2.1 1 (Finset.mem_univ 1)
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let localValue := (Item5CenteredState.localState D).childPart H Γ slot.word comp a mask 1 z (.inr ())
    let ζ := (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (Item5ChildRequest.addressList old new marked none
      (addr.childRequests (D := D) H H Γ Γ mask l x 1)).cutoffMass F w =
      (if keep [] then ‖localValue‖ₑ else 0) +
        (if comp = .regular ∧ mask 1 slot.legs then ‖ζ‖ₑ * (old slot).cutoffMass F w else 0) := by
  intro slot comp z localValue ζ w
  let weight := if comp = .regular ∧ mask 1 slot.legs then ζ else 0
  let requests := [Item5ChildRequest.localTerm localValue, .oldRemainder slot weight]
  have hreq : addr.childRequests (D := D) H H Γ Γ mask l x 1 = requests :=
    addr.inheritedRightRequests (D := D) H Γ mask l x hi
  rw [hreq, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
  change (∑ i : Fin 2, (Item5ChildRequest.addressFamily old new marked none
    (requests.get i)).cutoffMass F w) = _
  have h₀ : requests.get 0 = .localTerm localValue := rfl
  have h₁ : requests.get 1 = .oldRemainder slot weight := rfl
  rw [Fin.sum_univ_two, h₀, h₁]
  simp only [Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale]
  have hlocal : (Item5AddressFamily.single localValue).cutoffMass F w =
      if keep [] then ‖localValue‖ₑ else 0 := by
    unfold w Item5AddressFamily.cutoffMass Item5AddressFamily.single Item5AddressFamily.allSegmentsWeight
    simp only [Fintype.sum_unique, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_ite, mul_one]
  rw [hlocal]
  unfold weight
  split_ifs <;> simp only [enorm_zero, zero_mul]

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
