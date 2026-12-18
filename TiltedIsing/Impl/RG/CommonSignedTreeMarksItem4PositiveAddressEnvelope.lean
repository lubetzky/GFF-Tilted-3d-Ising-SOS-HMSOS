-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositivePreparedEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalCarryRaw

/-! # The prepared envelope on the same canonical recursion addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem item4_prepared_successor_reindex
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (g : JetKernelOneStepPairingData D.p) {I : Type} (hR : R.Ix = I) (tag : I → Bool)
    (i : ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ I)) :
    let S := (D.rootInput H (R.insert (D.oldLocal H))).contract g
    let hS : S.Ix = ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ I) :=
      congrArg (fun I => ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ I)) hR
    let Q : KernelRoots D.p := ⟨I, R.term ∘ (Equiv.cast hR).symm, tag⟩
    S.term ((Equiv.cast hS).symm i) =
      ((D.rootInput H (Q.insert (D.oldLocal H))).contract g).term i := by
  obtain ⟨A, F, t⟩ := R
  change A = I at hR
  subst I
  intro S hS Q
  have hcast : (Equiv.cast hS).symm i = i := by
    change (Equiv.cast (rfl : ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ A) =
      ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ A))).symm i = i
    rfl
  rw [hcast]
  rfl

/-- Reindex the positive-shell contraction using precisely the canonical
inherited root addresses. Its raw value is independent of the tag
chosen here for the auxiliary family used to bound it. -/
theorem KernelChart.item4AddressedOut_succ_term
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ)
    (tag : Item4RootIx j → Bool) (i : Item4RootIx (j + 1)) :
    let H : Hist (j + 1) := fun i => h i.val
    let R : KernelRoots D.p :=
      ⟨Item4RootIx j, fun i => D.rem (j + 1) ((D.item4AddressedOut V h g j).term i), tag⟩
    (D.item4AddressedOut V h g (j + 1)).term i =
      ((D.rootInput H (R.insert (D.oldLocal H))).contract (g (j + 1))).term i := by
  intro H R
  let P := D.pairedRootOut V h g j
  let Q := P.map (D.rem (j + 1))
  have hQ : Q.Ix = Item4RootIx j := D.pairedRootOut_ix V h g j
  let S := (D.rootInput H (Q.insert (D.oldLocal H))).contract (g (j + 1))
  have hS : S.Ix = Item4RootIx (j + 1) :=
    congrArg (fun I => ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ I)) hQ
  have hp : D.pairedRootOut V h g (j + 1) = S := D.pairedRootOut_succ V h g j
  have hform : (D.item4AddressedOut V h g (j + 1)).term i = S.term ((Equiv.cast hS).symm i) := by
    let G (K : KernelRoots D.p) (e : K.Ix = Item4RootIx (j + 1)) := K.term ((Equiv.cast e).symm i)
    have hG : ∀ (S' T : KernelRoots D.p) (hST : S' = T) (hs : S'.Ix = Item4RootIx (j + 1))
        (ht : T.Ix = Item4RootIx (j + 1)), G S' hs = G T ht := by
      intro S' T hST hs ht
      cases hST
      rfl
    exact hG _ _ hp (D.pairedRootOut_ix V h g (j + 1)) hS
  exact hform.trans (item4_prepared_successor_reindex D H Q (g (j + 1)) hQ tag i)

/-- One positive step of the ordinary reserve induction. Keep the
uniform bound on the remainder envelope's total mass and allow a
scale-dependent bound on the raw local carries. -/
theorem KernelChart.item4_positiveShellEnvelope_of_joined (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (b M : ℝ), 1 ≤ b → 1 ≤ M →
      ∃ L : ℝ, 0 < L ∧
      ∀ {j : ℕ} {I Y : Type} (U : Set Y) (H : Y → Hist (j + 1))
        (K : I → Y → JetKernel D.p) (tag : I → Bool) (g : Y → JetKernelOneStepPairingData D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {c₁ cΓ radius ε x : ℝ},
        0 < c₁ → 0 < cΓ → 0 ≤ radius → 0 ≤ ε → ε ≤ 1 → 0 ≤ x →
        Real.sqrt cΓ / b ≤ 6 / 125 →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let ζ (y : Y) := 1 + KernelChart.z (H y)
        (∀ y ∈ U, ‖(H y (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z (H y)‖ ≤ ε ∧
          ‖KernelChart.z (H y)‖ ≤ 1 / 96) →
        (∀ y ∈ U, ∃ S : JetKernelTreeShellControl (g y) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
          D.loc = .sine → S.HasDisplacementBound radius) →
        (D.loc = .sine → radius ≤ M * s ∧
          ∀ y ∈ U, ∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (u : Pt) := ‖sineWickCovariance (g y).value a b (l, u) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s u
            Summable G ∧ (∑' u, G u) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ m : I → ℝ, Summable m → (∀ i, 0 ≤ m i) → (∑' i, m i) ≤ x →
        (∀ y ∈ U, ∀ i, (K i y).IsIrrelevant ∧ wickJoinedNormAt (K i y) κ b s ≤ ENNReal.ofReal (m i)) →
        let G := ∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)
        let τ := Real.sqrt cΓ / b / (24 / 25)
        let z := G * (x + L * ε)
        (c₁ / cΓ) * z ≤ 1 →
        let J := Unit ⊕ Unit ⊕ Unit ⊕ I
        let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag⟩
        let V (y : Y) := D.rootInput (H y) ((R y).insert (D.oldLocal (H y)))
        let O (y : Y) := (V y).contract (rescalePairing (g y) (ζ y))
        ∃ v r : ContractIx J → ℝ, Summable v ∧ Summable r ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ r i) ∧
          (∑' i, r i) ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) * x +
            C * (4 * jetKernelOneStepSelfConstant * τ ^ 2 * z + 2 * (c₁ / cΓ) * z ^ 2) ∧
          ∀ y ∈ U, ∀ i, ((O y).term i).normAt κ b t ≤ ENNReal.ofReal (v i) ∧
            wickJoinedNormAt (D.rem (j + 2) ((O y).term i)) κ b t ≤ ENNReal.ofReal (r i) := by
  obtain ⟨a, ha, hcount⟩ := D.item4_positivePreparedEnvelope_of_joined
  obtain ⟨b₀, hb₀, hroot⟩ := D.item4_positiveRootEnvelope_of_pretrim
  refine ⟨min a b₀, lt_min ha hb₀, ?_⟩
  intro κ hκ hk
  obtain ⟨C, hC, hroot⟩ := hroot κ hκ (hk.trans (min_le_right _ _))
  refine ⟨C, hC, ?_⟩
  intro b M hb hM
  obtain ⟨L, hL, hcount⟩ := hcount κ hκ (hk.trans (min_le_left _ _)) b M hb hM
  refine ⟨L, hL, ?_⟩
  intro j I Y U H K tag g hv c₁ cΓ radius ε x hc₁ hcΓ hr hε hε₁ hx hτ s t ζ hh hS hlines
    m hm hm₀ hmx hK G τ z hsmall J R V O
  obtain ⟨w, hw, hw₀, hwm, hW⟩ := hcount U H K tag g hv hc₁ hcΓ hr hε hε₁ hx hτ hh hS hlines
    m hm hm₀ hmx (fun y hy i => (hK y hy i).2) hsmall
  obtain ⟨B, hB, hLoc⟩ := D.item4_localCarry_rawEnvelope j κ b hκ.le (zero_lt_one.trans_le hb)
  obtain ⟨v, r, hv₀, hr₀, h₀, hsum, hVal⟩ := hroot b hb j hv U H K tag
    (fun y => rescalePairing (g y) (ζ y)) m B hm hm₀ hB
    (fun y hy => (hh y hy).2.2) hK
    (fun y hy => hLoc (H y) ((hh y hy).1.trans hε₁) (hh y hy).2.2) w hw hw₀ hW
  refine ⟨v, r, hv₀, hr₀, h₀, hsum.trans ?_, hVal⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hmx (by positivity)) (mul_le_mul_of_nonneg_left hwm hC.le)

end TiltedIsing.Impl.RG.Packet3
