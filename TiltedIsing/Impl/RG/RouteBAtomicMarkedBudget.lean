-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicMarkedBudgetOn
public import TiltedIsing.Impl.RG.F54ReferenceRun
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunY
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
public import TiltedIsing.Impl.RG.RouteBLocalMassProjection

/-! # Pointwise inputs for the atomic marked budget -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Metric Set FiniteWindow.TwoRun
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal Topology

/-- The order-two Item 5 cost certificate at the chosen prices. -/
@[expose] def Packet8RouteBItem5CostAt (D : KernelChart)
    (c₁ cΓ κ₀ ρ Cend Cz Cs k b ε : ℝ) : Prop :=
  0 < k ∧ k ≤ κ₀ ∧ 1 ≤ b ∧ ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (X Y : Item5PrescribedExpansion D) (δ K : ℝ), 0 ≤ δ → δ ≤ ε → 0 ≤ K →
      ∀ j : ℕ, X.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
        Y.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
        X.DifferenceBudget Y k b ρ c₁ cΓ 1 0 K (fun t => K * decay (1/32)^t) j →
        p180CountCost a (infraredScale D.shell j) (fun _ : Unit =>
          p180Item5Pair (item5Difference (Y.connectedOutput j) (X.connectedOutput j))) ≤
          ENNReal.ofReal (C * K * (decay (1/4)^j +
            ∑ t ∈ Finset.range (j+1), decay (1/4)^(j-t) * decay (1/32)^t))

/-- The restored reference expansion meets the ordinary and two-source
admissibility estimates at each shell. -/
@[expose] def Packet8RouteBReferenceRowsAt {D : KernelChart} (X : Item5PrescribedExpansion D)
    (c₁ cΓ ρ Cend Cz Cs k b δ : ℝ) : Prop :=
  ∀ j, X.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j

/-- The native expansion is admissible and reads the selected trajectory's
pointwise lattice shells with the shared source calibration. -/
@[expose] def Packet8RouteBNativeRowsAt
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (Y : Item5PrescribedExpansion (physicalKernelChart (movingNativeChart T.outer) false))
    (v : ℂ) (r c₁ cΓ ρ Cend Cz Cs k b δ : ℝ) : Prop :=
  T.ShellPointwise ∧
  (∀ j, Y.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) ∧
  ∀ j i t p, p ∈ ball 0 r → ∀ u,
    HasSum (fun z : ℤ × ℤ => heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u →
    p180Item5Read v Y j i t p u

/-- The matched difference uses the same prices as the two admissible runs. -/
@[expose] def Packet8RouteBDifferenceAt {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (c₁ cΓ ρ k b K : ℝ) : Prop :=
  0 ≤ K ∧
  ∀ j, X.DifferenceBudget Y k b ρ c₁ cΓ 1 0 K (fun t => K * decay (1/32)^t) j

/-- The signed comparison and the weighted difference identify the reference
multiplier and its convergent readout on the native trajectory's band. -/
theorem packet8RouteB_planeRead_of_rows
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {g r : ℝ} (hr : 0 < r)
    {c : Fin 3 → Bool → ℂ} {c₁ cΓ κ₀ ρ Cend Cz Cs k b ε δ K : ℝ} {v : ℂ}
    {X Y : Item5PrescribedExpansion (physicalKernelChart (movingNativeChart T.outer) false)}
    (h₁ : Packet8RouteBItem5CostAt
      (physicalKernelChart (movingNativeChart T.outer) false) c₁ cΓ κ₀ ρ Cend Cz Cs k b ε)
    (h₂ : Packet8RouteBReferenceRowsAt X c₁ cΓ ρ Cend Cz Cs k b δ)
    (h₃ : Packet8F54PlaneIdentity T.native g r c v X)
    (h₄ : Packet8RouteBNativeRowsAt T Y v r c₁ cΓ ρ Cend Cz Cs k b δ)
    (h₅ : Packet8RouteBDifferenceAt X Y c₁ cΓ ρ k b K) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) :
    let U := p180Item5Plane v X
    Packet8PlaneShellMultiplier T.native g (packet8NativeBall r) c U ∧
      ∀ j i t p, p ∈ ball 0 r → p180Item5Read v X j i t p (U j i t (packet8Refl p)) := by
  intro U
  obtain ⟨_, _, _, a, C, ha, _, hCost⟩ := h₁
  obtain ⟨hLat, hY, hReadY⟩ := h₄
  obtain ⟨hK, hXY⟩ := h₅
  have hcost j := hCost X Y δ K hδ hδε hK j (h₂ j) (hY j) (hXY j)
  have hMass : ∀ j i t, Summable fun z => ‖p180Item5Kernel v X j i t z‖ :=
    fun j i t => summable_item5Kernel_of_difference v X Y j i t
      (summable_item5Kernel_native T hr hLat v Y hReadY j i t)
      (summable_item5Difference_of_cost X Y j ha
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcost j)) i t)
  exact ⟨packet8PlaneShellMultiplier_p180Item5Plane v X hMass h₃,
    fun j i t p _ => p180Item5Read_plane v X hMass j i t p⟩

/-- The projected physical run supplies the native shell and admissibility data
for the small-momentum comparison. -/
@[expose] def Packet8RouteBProjectedNativeRowsAt
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (ell c₁ cΓ ρ Cend Cz Cs k b δ : ℝ) : Prop :=
  T.ShellPointwise ∧ ∀ j,
    ((packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell).Admissible
      k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j

/-- Calibrate the projected auxiliary run against the actual physical shells
on the test ball, with absolute summability of each tested row. -/
@[expose] def Packet8RouteBProjectedBandReadAt
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (ell r : ℝ) : Prop :=
  let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
  let v := (((ell : ℂ) ^ 2)⁻¹)
  Packet8NativeYBandCalibration T Y v r ∧
    ∀ j i t p, p ∈ ball 0 r →
      Summable (fun z : ℤ × ℤ => ‖heightTestPhase p (-z) *
        (2 * (v * p180Item5Pair (Y.connectedOutput j) ![i, t] z))‖)

/-- The Item 5 prices and a positive activity threshold precede the cold
cutoff. At each trace the same certificate governs both expansions. -/
@[expose] def Packet8RouteBLeafInputsOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C r : ℝ) : Prop :=
  0 < r ∧ ∃ c₁ cΓ κ₀ ρ Cend Cz Cs ε : ℝ,
    0 < c₁ ∧ 0 < cΓ ∧ 0 < κ₀ ∧ 0 < ρ ∧ 0 < Cend ∧ 0 ≤ Cz ∧ 0 < Cs ∧ 0 < ε ∧
    Packet8AtomicEventuallyOn P fun A J =>
      ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
        (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
          (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C),
      let T := A.trajectory
      let D := physicalKernelChart (movingNativeChart T.outer) false
      ∃ (k b : ℝ) (X : Item5PrescribedExpansion D) (ell δ K : ℝ)
        (U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ),
        let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
        let v := (((ell : ℂ) ^ 2)⁻¹)
        0 < ell ∧ 0 ≤ δ ∧ δ ≤ ε ∧
        Packet8RouteBItem5CostAt D c₁ cΓ κ₀ ρ Cend Cz Cs k b ε ∧
        Packet8RouteBReferenceRowsAt X c₁ cΓ ρ Cend Cz Cs k b δ ∧
        Packet8PlaneShellMultiplier T.native (J.inverse T.quarticLimit) (packet8NativeBall r)
          (packet9ChiralityTransport T.native (Classical.choice hd).c) U ∧
        (∀ j i t p, p ∈ ball 0 r →
          p180Item5Read v X j i t p (U j i t (packet8Refl p))) ∧
        Packet8RouteBNativeRowsAt T Y v r c₁ cΓ ρ Cend Cz Cs k b δ ∧
        Packet8RouteBDifferenceAt X Y c₁ cΓ ρ k b K

/-- Assemble the leaf premise from the six estimates on the reference and
projected physical expansions. -/
theorem packet8RouteBLeafInputsOn_of_selectedRows
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {C r c₁ cΓ κ₀ ρ Cend Cz Cs ε : ℝ} (hr : 0 < r)
    (h₁p : 0 < c₁) (hΓ : 0 < cΓ) (hκ : 0 < κ₀) (hρ : 0 < ρ)
    (hEnd : 0 < Cend) (hCz : 0 ≤ Cz) (hCs : 0 < Cs) (hε : 0 < ε)
    (h : Packet8AtomicEventuallyOn P fun A J =>
      ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
        (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
          (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C),
      let T := A.trajectory
      let D := physicalKernelChart (movingNativeChart T.outer) false
      ∃ (k b : ℝ) (X : Item5PrescribedExpansion D) (ell δ K : ℝ),
        let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
        let v := (((ell : ℂ) ^ 2)⁻¹)
        0 < ell ∧ 0 ≤ δ ∧ δ ≤ ε ∧
        Packet8RouteBItem5CostAt D c₁ cΓ κ₀ ρ Cend Cz Cs k b ε ∧
        Packet8RouteBReferenceRowsAt X c₁ cΓ ρ Cend Cz Cs k b δ ∧
        Packet8F54PlaneIdentity T.native (J.inverse T.quarticLimit) r
          (packet9ChiralityTransport T.native (Classical.choice hd).c) v X ∧
        Packet8RouteBProjectedNativeRowsAt T ell c₁ cΓ ρ Cend Cz Cs k b δ ∧
        Packet8RouteBDifferenceAt X Y c₁ cΓ ρ k b K ∧
        Packet8RouteBProjectedBandReadAt T ell r) :
    Packet8RouteBLeafInputsOn P C r := by
  refine ⟨hr, c₁, cΓ, κ₀, ρ, Cend, Cz, Cs, ε, h₁p, hΓ, hκ, hρ, hEnd, hCz, hCs, hε, ?_⟩
  filter_upwards [h] with β₀ hAt hbase β hβ hb x y hx hd
  obtain ⟨k, b, X, ell, δ, K, hell, hδ, hδε, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    hAt hbase β hβ hb x y hx hd
  let T := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
    F hF P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx).trajectory
  let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
  let v := (((ell : ℂ) ^ 2)⁻¹)
  have hRows : Packet8RouteBNativeRowsAt T Y v r c₁ cΓ ρ Cend Cz Cs k b δ :=
    ⟨h₄.1, h₄.2, p180Item5Read_of_nativeYBandCalibration T Y v h₆.1 h₆.2⟩
  obtain ⟨hU, hRead⟩ := packet8RouteB_planeRead_of_rows T hr h₁ h₂ h₃ hRows h₅ hδ hδε
  exact ⟨k, b, X, ell, δ, K, p180Item5Plane v X, hell, hδ, hδε, h₁, h₂, hU, hRead,
    hRows, h₅⟩

/-- Apply the projected comparison at the exact trace and density of the
atomic leaf. -/
theorem packet8AtomicMarkedBudgetOn_of_routeBLeafInputs
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {C r : ℝ} (h : Packet8RouteBLeafInputsOn P C r) :
    Packet8AtomicMarkedBudgetOn P C r := by
  obtain ⟨hr, c₁, cΓ, κ₀, ρ, Cend, Cz, Cs, ε, _, _, _, _, _, _, _, _, h⟩ := h
  filter_upwards [h] with β₀ hAt hbase β hβ hb x y hx hd
  obtain ⟨k, b, X, ell, δ, K, U, _, hδ, hδε, h₁, h₂, hU, hRead, h₄, h₅⟩ :=
    hAt hbase β hβ hb x y hx hd
  let T := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
    F hF P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx).trajectory
  let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
  let v := (((ell : ℂ) ^ 2)⁻¹)
  obtain ⟨_, _, _, a, C', ha, hC', hCost⟩ := h₁
  obtain ⟨hLat, hY, hReadY⟩ := h₄
  obtain ⟨hK, hXY⟩ := h₅
  obtain ⟨B, L, V, Q, _, hL, hV, hBudget⟩ :=
    p180MarkedBudget_of_item5 _ hr hU X Y hLat v hReadY hRead ha
      ⟨C' * K, mul_nonneg hC'.le hK⟩
      (fun j => hCost X Y δ K hδ hδε hK j (h₂ j) (hY j) (hXY j))
  exact ⟨a, B, L, V, U, Q, ha, hL, hV, hBudget⟩

end TiltedIsing.Impl.RG.Weak51
