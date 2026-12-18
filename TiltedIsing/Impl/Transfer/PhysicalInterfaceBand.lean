-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceTranslations

/-! # Actual band configurations and physical roots
Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]. The equivalence here counts each
band spin once, and retains the frozen no-bubble restriction.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- Bubble-free interfaces rooted by `(T₃ I)(0)=0`, Proposition 6.19 [`prop:physical-interface-law`]. -/
abbrev PhysicalInterfaceRoot (n Θ₁ Θ₂ : ℕ+) :=
  {I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ // physicalInterfaceRootHeight I = 0}

/-- Remove the single common vertical constant, the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceRootOf {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : PhysicalInterfaceRoot n Θ₁ Θ₂ :=
  ⟨physicalInterfaceVerticalAction (-physicalInterfaceRootHeight I) I, by
    rw [physicalInterfaceRootHeight_action]; omega⟩

@[simp] theorem physicalInterfaceRootOf_action {n Θ₁ Θ₂ : ℕ+}
    (k : ℤ) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    physicalInterfaceRootOf (physicalInterfaceVerticalAction k I) = physicalInterfaceRootOf I := by
  apply Subtype.ext
  simp only [physicalInterfaceRootOf, physicalInterfaceRootHeight_action,
    physicalInterfaceVerticalAction_comp]
  congr 1
  omega

@[simp] theorem physicalInterfaceRootOf_root {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : physicalInterfaceRootOf I.1 = I := by
  apply Subtype.ext
  simp [physicalInterfaceRootOf, I.2]

/-- A band configuration, as an element of the same unbounded carrier.
There is no multiplicity for its possible existential slab witnesses. -/
def physicalInterfaceBandInclusion {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (I : BubbleFreeInterfaceConfig n Θ₁ Θ₂ M) : UnboundedBubbleFreeInterface n Θ₁ Θ₂ :=
  ⟨I.1.1, M, I.1.2, I.2⟩

/-- The allowed integer shifts of a rooted interface, the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
abbrev PhysicalInterfaceBandShifts {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (M : ℕ) :=
  {k : ℤ // InterfaceFitsBand n Θ₁ Θ₂ I.1.1 M k}

/-- Every allowed-shift set is finite, including when no shift fits the band. -/
theorem physicalInterfaceBandShifts_finite {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (M : ℕ) :
    {k : ℤ | InterfaceFitsBand n Θ₁ Θ₂ I.1.1 M k}.Finite := by
  obtain ⟨N,hN,_⟩ := I.1.2
  obtain ⟨d,hd,hd'⟩ := exists_vertical_crossing n Θ₁ Θ₂ N I.1.1 hN
  exact (Finset.finite_toSet _).subset
    (interfaceBandShifts_subset_interval n Θ₁ Θ₂ I.1.1 M d hd hd')

/-- The number of allowed shifts is exactly the source `b_M(I)`, with
zero when the band has no representative (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterfaceBandShifts_natCard {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (M : ℕ) :
    Nat.card (PhysicalInterfaceBandShifts I M) =
      interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 M := rfl

/-- From a rooted interface and an allowed shift, recover the actual band spin. -/
def physicalInterfaceBandOfShift {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : PhysicalInterfaceBandShifts I M) :
    BubbleFreeInterfaceConfig n Θ₁ Θ₂ M := by
  let N := I.1.2.choose
  have hN := I.1.2.choose_spec.1
  have hNB := I.1.2.choose_spec.2
  have ht := (interfaceFitsBand_iff_translate_mem n Θ₁ Θ₂ N M I.1.1 hN k.1).mp k.2
  exact ⟨⟨interfaceVerticalTranslate I.1.1 k.1, ht⟩,
    physicalInterface_vertical_bubbleFree n Θ₁ Θ₂ N M I.1.1 hN hNB k.1 ht⟩

@[simp] theorem physicalInterfaceBandOfShift_val {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : PhysicalInterfaceBandShifts I M) :
    (physicalInterfaceBandOfShift I k).1.1 = interfaceVerticalTranslate I.1.1 k.1 := rfl

private theorem bandOfShift_inclusion {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : PhysicalInterfaceBandShifts I M) :
    physicalInterfaceBandInclusion (physicalInterfaceBandOfShift I k) =
      physicalInterfaceVerticalAction k.1 I.1 := by
  apply Subtype.ext
  rfl

/-- Physical rooting gives a bijection between actual band configurations and
pairs of a rooted interface and a fitting vertical shift (the proof of Proposition 6.19 [`prop:physical-interface-law`]).
The inverse is actual spin translation, rather than a formal multiplicity. -/
def physicalInterfaceBandEquiv (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    BubbleFreeInterfaceConfig n Θ₁ Θ₂ M ≃
      Σ I : PhysicalInterfaceRoot n Θ₁ Θ₂, PhysicalInterfaceBandShifts I M where
  toFun J := by
    let I := physicalInterfaceBandInclusion J
    refine ⟨physicalInterfaceRootOf I, physicalInterfaceRootHeight I, ?_⟩
    have he : interfaceVerticalTranslate (physicalInterfaceRootOf I).1.1
        (physicalInterfaceRootHeight I) = J.1.1 := by
      have h := physicalInterfaceVerticalAction_comp (physicalInterfaceRootHeight I)
        (-physicalInterfaceRootHeight I) I
      simpa [physicalInterfaceRootOf, physicalInterfaceBandInclusion, I] using congrArg Subtype.val h
    apply (interfaceFitsBand_iff_translate_mem n Θ₁ Θ₂
      (physicalInterfaceRootOf I).1.2.choose M _
      (physicalInterfaceRootOf I).1.2.choose_spec.1 _).mpr
    rw [he]
    exact J.1.2
  invFun p := physicalInterfaceBandOfShift p.1 p.2
  left_inv J := by
    apply Subtype.ext
    apply Subtype.ext
    change interfaceVerticalTranslate
      (physicalInterfaceRootOf (physicalInterfaceBandInclusion J)).1.1
      (physicalInterfaceRootHeight (physicalInterfaceBandInclusion J)) = J.1.1
    have h := physicalInterfaceVerticalAction_comp
      (physicalInterfaceRootHeight (physicalInterfaceBandInclusion J))
      (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion J))
      (physicalInterfaceBandInclusion J)
    simpa [physicalInterfaceRootOf, physicalInterfaceBandInclusion] using congrArg Subtype.val h
  right_inv p := by
    rcases p with ⟨I,k⟩
    have hroot : physicalInterfaceRootOf (physicalInterfaceBandInclusion
        (physicalInterfaceBandOfShift I k)) = I := by
      rw [bandOfShift_inclusion, physicalInterfaceRootOf_action, physicalInterfaceRootOf_root]
    apply Sigma.ext hroot
    apply (Subtype.heq_iff_coe_eq (by
      intro z
      change InterfaceFitsBand n Θ₁ Θ₂
        (physicalInterfaceRootOf (physicalInterfaceBandInclusion
          (physicalInterfaceBandOfShift I k))).1.1 M z ↔
        InterfaceFitsBand n Θ₁ Θ₂ I.1.1 M z
      rw [hroot])).mpr
    change physicalInterfaceRootHeight (physicalInterfaceBandInclusion
      (physicalInterfaceBandOfShift I k)) = k.1
    rw [bandOfShift_inclusion, physicalInterfaceRootHeight_action, I.2, zero_add]

/-- An unconditional nonnegative counting identity for arbitrary rooted weights.
For the source perturbed law the remaining, separate task is to identify its
translation-invariant weight with `w ∘ physicalInterfaceRootOf`.
The proof of Proposition 6.19 [`prop:physical-interface-law`]; no finiteness of the infinite-height partition is assumed. -/
theorem physicalInterface_band_sum (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (w : PhysicalInterfaceRoot n Θ₁ Θ₂ → ENNReal) :
    (∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ M,
      w (physicalInterfaceRootOf (physicalInterfaceBandInclusion J))) =
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 M : ENNReal) * w I := by
  let e := physicalInterfaceBandEquiv n Θ₁ Θ₂ M
  calc
    _ = ∑' p : (Σ I : PhysicalInterfaceRoot n Θ₁ Θ₂, PhysicalInterfaceBandShifts I M),
        w p.1 := e.tsum_eq (fun p => w p.1)
    _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        ∑' _ : PhysicalInterfaceBandShifts I M, w I := ENNReal.tsum_sigma (fun I _ => w I)
    _ = _ := by
      apply tsum_congr
      intro I
      letI : Fintype (PhysicalInterfaceBandShifts I M) :=
        (physicalInterfaceBandShifts_finite I M).fintype
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, physicalInterfaceBandShifts_natCard]

/-- Eventwise version of the exact band count. This is the pushforward identity
needed before normalizing the band law (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterface_band_event_sum (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (w : PhysicalInterfaceRoot n Θ₁ Θ₂ → ENNReal)
    (E : Set (PhysicalInterfaceRoot n Θ₁ Θ₂)) :
    (∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ M,
      if physicalInterfaceRootOf (physicalInterfaceBandInclusion J) ∈ E
      then w (physicalInterfaceRootOf (physicalInterfaceBandInclusion J)) else 0) =
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        if I ∈ E then
          (interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 M : ENNReal) * w I else 0 := by
  rw [physicalInterface_band_sum n Θ₁ Θ₂ M (fun I => if I ∈ E then w I else 0)]
  apply tsum_congr
  intro I
  split_ifs <;> simp

/-- The excess Boltzmann weight on actual rooted interfaces, Proposition 6.19 [`prop:physical-interface-law`].
This is the unperturbed case `U=0`, not a replacement contact functional. -/
def physicalInterfaceBoltzmann (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ENNReal :=
  ENNReal.ofReal (Real.exp (-β *
    ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂)))

/-- The unperturbed band partition sum is exactly the rooted sum with
the actual translate multiplicity, the proof of Proposition 6.19 [`prop:physical-interface-law`] with `U=0`.
The left side uses the frozen disagreement-bond energy of each band spin. -/
theorem physicalInterface_band_unperturbed_sum (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    (∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ M,
      ENNReal.ofReal (Real.exp (-β * ((TiltedIsing.isingEnergy n J.1.1 : ℝ) -
        TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂)))) =
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 M : ENNReal) *
          physicalInterfaceBoltzmann β I := by
  rw [← physicalInterface_band_sum]
  apply tsum_congr
  intro J
  unfold physicalInterfaceBoltzmann physicalInterfaceRootOf
  simp only [physicalInterfaceVerticalAction_val]
  rw [physicalInterface_area_vertical]
  rfl

end
end TiltedIsing.Impl.Transfer
