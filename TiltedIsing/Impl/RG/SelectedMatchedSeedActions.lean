-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMarkedMassIdentity
public import TiltedIsing.Impl.RG.SelectedP7DepthZero
public import TiltedIsing.Impl.RG.SelectedReceiverBridge
public import TiltedIsing.Impl.RG.SelectedReceiverMoments
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-! The marked base action is written on the selected chart disc, in the same contact units
used by the localized receiver. -/

theorem q9MarkedSeedLocalAction_eq_contact_selectedDisc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : W.weights × DressedSourceParameter s.val b)
      (source : Fin 3 → Bool → ℂ) (col : Fin 1 → Fin 3)
      (p : Slots 2 1 → Plane) (g : ℝ), ‖(g : ℂ)‖ < δ →
      ∀ L₀ : ℝ, vacuumRatio (packet7C3SelectedChart P i) g L₀ →
      ∀ V : State, RestoredSeed (packet7C3SelectedChart P i) g source (V 0) →
      ∀ α : Fin 2 → Bool × Bool,
        receiverLocalAction (packet7C3SelectedChart P i) (V 0) col α p =
          nativeDivisor (packet7C3SelectedChart P i) (g : ℂ) 0 *
            receiverAction (packet7C3SelectedChart P i)
              (receiverContact (packet7C3SelectedChart P i) g source 0)
              col α p := by
  obtain ⟨δ, hδ, hmass⟩ :=
    q9MarkedSeedMass_eq_wordDifference_selectedDisc P
  refine ⟨δ, hδ, ?_⟩
  intro i source col p g hg L₀ hratio V hs α
  rw [q9MarkedLoc_eq_twoCanonicalSeedMass
    (packet7C3SelectedChart P i) g source V hs col α p]
  rw [q9MarkedContactAction_eq_wordDifference
    (packet7C3SelectedChart P i) g source col α p]
  exact hmass i source col p g hg L₀ hratio V hs α

/-- The marked contact identity supplies the local comparison for the receiver
action lemma. Incoming mass supplies its finite-variation and moment inputs. -/
theorem q9MarkedReceiverAction_of_incomingMass_selectedDisc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : W.weights × DressedSourceParameter s.val b)
      (source : Fin 3 → Bool → ℂ) (col : Fin 1 → Fin 3)
      (p : Slots 2 1 → Plane) (g : ℝ), ‖(g : ℂ)‖ < δ →
      ∀ L₀ : ℝ, vacuumRatio (packet7C3SelectedChart P i) g L₀ →
      ∀ (V : State), RestoredSeed (packet7C3SelectedChart P i) g source (V 0) →
      ∀ κ : ℝ, 0 < κ → incomingMass (packet7C3SelectedChart P i) g κ V →
      ∀ (α : Fin 2 → Bool × Bool) (hp : ∑ a, p a = 0),
        receiverAction (packet7C3SelectedChart P i)
          (receiverWords (packet7C3SelectedChart P i) g source 0 (V 0)) col α p =
        receiverAction (packet7C3SelectedChart P i)
          (prepared (packet7C3SelectedChart P i) g 0 (V 0)) col α p := by
  obtain ⟨δ, hδ, hlocal⟩ := q9MarkedSeedLocalAction_eq_contact_selectedDisc P
  refine ⟨δ, hδ, ?_⟩
  intro i source col p g hg L₀ hratio V hs κ hκ hMass α hp
  let D := packet7C3SelectedChart P i
  have hd : nativeDivisor D (g : ℂ) 0 ≠ 0 :=
    nativeDivisor_ne_zero_of_stepRatio_le D (g : ℂ) 0 (hratio.2.1 0)
  have hscaled : receiverLocalAction D (prepared D g 0 (V 0)) col α p =
      (nativeDivisor D (g : ℂ) 0)⁻¹ * receiverLocalAction D (V 0) col α p := by
    rw [q9MarkedLoc, q9MarkedLoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [prepared, nativeDivisor_eq_one_add_stepRatio, smul_eq_mul, mul_left_comm]
  have hseed := hlocal i source col p g hg L₀ hratio V hs α
  have hcontact : receiverLocalAction D (prepared D g 0 (V 0)) col α p =
      receiverAction D (receiverContact D g source 0) col α p := by
    rw [hscaled, hseed]
    simp only [D]
    calc
      _ = ((nativeDivisor (packet7C3SelectedChart P i) (g : ℂ) 0)⁻¹ *
          nativeDivisor (packet7C3SelectedChart P i) (g : ℂ) 0) *
          receiverAction (packet7C3SelectedChart P i)
            (receiverContact (packet7C3SelectedChart P i) g source 0) col α p := by
          rw [← mul_assoc]
      _ = _ := by rw [inv_mul_cancel₀ hd, one_mul]
  have hinputs := receiverActionMassInputs_of_incomingMass D g κ V hκ hMass
  refine receiverAction_of_contacts (he := by decide) (hf := by decide)
    (hm := by omega) D g source 0 (V 0) col α p hp ?_ ?_ hcontact
  · intro β
    exact hinputs.1 0 2 1 (by decide) (by decide) (by omega) col β
  · exact hinputs.2 0 2 1 (by decide) (by decide) (by omega) col

/-- Shrink the selected run's coupling radius to intersect it with a prescribed
small disc. This lets the `|g| < ε` binder carry the uniform radius. -/
theorem onSelected_intersect_coupling_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b)
    (Q : AdaptedInfraredCutoffData → ℝ → ℝ → ℝ → ℝ → (Fin 3 → Bool → ℂ) → Prop)
    (h : onSelected P Q) (r : ℝ) (hr : 0 < r) :
    ∃ ε κ L₀ : ℝ, 0 < ε ∧ ε ≤ r ∧ 0 < κ ∧
      ∀ i : W.weights × DressedSourceParameter s.val b,
        let D := packet7C3SelectedChart P i
        ∀ {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
          {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d C : ℝ}
          {ν : TiltedIsing.Impl.Transfer.StationaryErgodicLozengeLaw}
          (T : Packet8NativeTrajectoryAt hb hx w d), T.native = D →
          ∃ ρ : ℝ, Packet9BandRadius T.native ρ ∧
            ∀ (M : Packet8NativeSelectedMemberAt ν T) (inv : ℝ → ℝ)
              (δ : ℝ) (hδ : 0 < δ)
              (hZ : ∀ u : ℝ, |u| < δ → ∀ j, 0 < (packet7C3Field T.native u j).re)
              (Md : Packet8NativeSelectedDensityAt M
                (packet7C3ReferenceDensityHistory T.native inv δ hδ hZ) C),
              let g := inv T.quarticLimit
              |g| < ε → (hSmallDisc : |g| < δ) →
                Q T.native g ρ κ L₀ (packet9ChiralityTransport T.native Md.c) := by
  obtain ⟨ε₀, κ, L₀, hε₀, hκ, hrun⟩ := h
  let ε := min ε₀ r
  refine ⟨ε, κ, L₀, lt_min hε₀ hr, min_le_right _ _, hκ, ?_⟩
  intro i D F β x y hb hx w d C ν T hT
  obtain ⟨ρ, hρ, hrun⟩ := hrun i (C := C) (ν := ν) T hT
  refine ⟨ρ, hρ, fun M inv δ hδ hZ Md hg hSmallDisc => ?_⟩
  exact hrun M inv δ hδ hZ Md (lt_of_lt_of_le hg (min_le_left _ _)) hSmallDisc

/-- The selected run, with its chirality-transported source, satisfies the
marked depth-zero receiver action on the intersected coupling disc. -/
theorem q9MarkedReceiverAction_onSelected
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b)
    (h : selectedPlaneSeedAndStep P) :
    onSelected P (fun D g ρ κ L₀ source =>
      ∃ V : State, RestoredSeed D g source (V 0) ∧ vacuumRatio D g L₀ ∧
        incomingMass D g κ V ∧
        ∀ (col : Fin 1 → Fin 3) (p : Slots 2 1 → Plane)
          (α : Fin 2 → Bool × Bool), ∑ a, p a = 0 →
          receiverAction D (receiverWords D g source 0 (V 0)) col α p =
            receiverAction D (prepared D g 0 (V 0)) col α p) := by
  obtain ⟨r, hr, hAction⟩ := q9MarkedReceiverAction_of_incomingMass_selectedDisc P
  obtain ⟨ε, κ, L₀, hε, hεr, hκ, hRun⟩ :=
    onSelected_intersect_coupling_disc P atMember h r hr
  refine ⟨ε, κ, L₀, hε, hκ, ?_⟩
  intro i D F β x y hb hx w d C ν T hT
  obtain ⟨ρ, hρ, hRun⟩ := hRun i (C := C) (ν := ν) T hT
  refine ⟨ρ, hρ, fun M inv δ hδ hZ Md hg hSmallDisc => ?_⟩
  rcases hRun M inv δ hδ hZ Md hg hSmallDisc with
    ⟨V, hs, _, hratio, hmass, _, _, _, _, _, _⟩
  refine ⟨V, hs, hratio, hmass, ?_⟩
  intro col p α hp
  have hg' : ‖((inv T.quarticLimit : ℝ) : ℂ)‖ < r := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (lt_of_lt_of_le hg hεr)
  have hAction' := hAction i (packet9ChiralityTransport T.native Md.c) col p
    (inv T.quarticLimit) hg' L₀ (by simpa [D, hT] using hratio) V
      (by simpa [D, hT] using hs) κ hκ (by simpa [D, hT] using hmass) α hp
  simpa [D, hT] using hAction'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
