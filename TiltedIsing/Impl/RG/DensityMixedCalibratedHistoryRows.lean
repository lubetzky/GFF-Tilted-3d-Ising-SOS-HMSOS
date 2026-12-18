-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMixedHistoryRows
public import TiltedIsing.Impl.RG.DensityMixedJoinLimits
public import TiltedIsing.Impl.RG.DensityMixedJoinRate
public import TiltedIsing.Impl.RG.DensityTransferReceivingMoments

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Finset TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock
open scoped Topology

/-- The three routed shell groups give the plane limits of every row in
the terminal, propagated-seed, and intermediate-join decomposition of
the full receiving history, provided the finite rows have that expansion. -/
theorem nativeReceivingMixed_evolution_tendsto_of_routedHistoryRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (k j : ℕ)
    (n : ℝ → ℤ × ℤ) (p : ℝ × ℝ)
    (Y : (L : ℝ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X H : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (J K : (Bool ⊕ ℕ) → Fin 3 → ℕ)
    (U V : (Bool ⊕ ℕ) → Fin 3 → ℤˣ)
    (a : (Bool ⊕ ℕ) → Fin 3 → ℂ)
    (hn : Tendsto (fun L => packet7C3WardPeriodicMode L (n L)) atTop (𝓝 p))
    (hkj : ∀ r i, K r i ≤ J r i)
    (hJ : ∀ r i, ‖nativeStepRatio D g (J r i)‖ ≤ 1 / 2)
    (hK : ∀ r i, ‖nativeStepRatio D g (K r i)‖ ≤ 1 / 2) :
    let R L := trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y L t))
      (fun t => (nativeOutgoingProbe D g w L t).comp
        (LinearMap.fst ℂ (Alg (irDim (packet7InitialRadius D) L))
          (Alg (irDim (packet7InitialRadius D) L))))
      (fun t => (nativeSourceUnit D g w L t, (0 : Alg (irDim (packet7InitialRadius D) L))))
    let U₀ L := nativeReceivingRemainder D g w L
    let T L := nativeReceivingTransfer D g L
    let emit L := scalarPart.comp (nativeReceivingMixed D g L j (Y L j))
    let terminal L := emit L (sourceRemainderEvolution (U₀ L) k j (X L), 0)
    let seed L := emit L (0, sourceRemainderEvolution (T L) k j (H L))
    let join L t := emit L (0, sourceRemainderEvolution (T L) (t + 1) j
      ((R L t (sourceRemainderEvolution (U₀ L) k t (X L), 0)).2))
    let row (r : Bool ⊕ ℕ) (L : ℝ) :=
      match r with
      | Sum.inl false => terminal L
      | Sum.inl true => seed L
      | Sum.inr t => join L t
    let finite (r : Bool ⊕ ℕ) (L : ℝ) :=
      ∑ i : Fin 3, a r i * (((L : ℂ)^2)⁻¹ *
        ∑ m ∈ Fintype.piFinset (fun _ : Fin 1 => irModes (packet7InitialRadius D) L),
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (J r i)
            (nativeStepRatio D g (J r i)) (U r i) (adaptedMode L (m 0)) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (K r i)
            (nativeStepRatio D g (K r i)) (V r i)
            (adaptedMode L (m 0) + packet7C3WardPeriodicMode L (n L)))
    let plane (r : Bool ⊕ ℕ) :=
      ∑ i : Fin 3, a r i * (((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
        ∫ x : Fin 1 → ℝ × ℝ,
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (J r i)
            (nativeStepRatio D g (J r i)) (U r i) (x 0) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (K r i)
            (nativeStepRatio D g (K r i)) (V r i) (x 0 + p))
    (∀ r L, row r L = finite r L) →
    Tendsto (fun L => emit L (sourceRemainderEvolution (R L) k j (X L, H L)))
      atTop (𝓝 (plane (Sum.inl false) + plane (Sum.inl true) +
        ∑ t ∈ Ico k j, plane (Sum.inr t))) := by
  intro R U₀ T emit terminal seed join row finite plane hrow
  let ι := Bool ⊕ ℕ
  have hRows := nativeReceivingHistoryRows_at_transfer_of_threeGroupExpansion
    (D := D) (g := g) (n := n) (p := p) (j := J) (k := K) (u := U) (v := V)
    (a := a) (row := row) hn hkj hJ hK (by
      intro r L
      simpa only [finite] using hrow r L)
  have hTerminal : Tendsto terminal atTop (𝓝 (plane (Sum.inl false))) := by
    simpa only [row, terminal] using (hRows (Sum.inl false)).1
  have hSeed : Tendsto seed atTop (𝓝 (plane (Sum.inl true))) := by
    simpa only [row, seed] using (hRows (Sum.inl true)).1
  have hJoin : ∀ t ∈ Ico k j, Tendsto (fun L => join L t) atTop
      (𝓝 (plane (Sum.inr t))) := by
    intro t ht
    simpa only [row, join] using (hRows (Sum.inr t)).1
  simpa only [R, U₀, T, emit, terminal, seed, join] using
    (nativeReceivingMixed_evolution_scalar_tendsto_of_join_limits
      D g w k j Y X H (plane (Sum.inl false)) (plane (Sum.inl true))
      (fun t => plane (Sum.inr t)) hTerminal hSeed hJoin)

/-- Strict margins above the three-group plane budgets turn the same
full-history row expansions into quarter-rate bounds for the terminal,
propagated-seed, and every intermediate join. -/
theorem nativeReceivingMixed_evolution_eventually_le_of_routedHistoryRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {k j : ℕ} (hkj0 : k ≤ j)
    (n : ℝ → ℤ × ℤ) (p : ℝ × ℝ)
    (Y : (L : ℝ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X H : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (J K : (Bool ⊕ ℕ) → Fin 3 → ℕ)
    (U V : (Bool ⊕ ℕ) → Fin 3 → ℤˣ)
    (a : (Bool ⊕ ℕ) → Fin 3 → ℂ)
    {s A B C : ℝ} (hs : 0 ≤ s) (hsr : s < decay (1 / 4)) (hC : 0 ≤ C)
    (hn : Tendsto (fun L => packet7C3WardPeriodicMode L (n L)) atTop (𝓝 p))
    (hkj : ∀ r i, K r i ≤ J r i)
    (hJ : ∀ r i, ‖nativeStepRatio D g (J r i)‖ ≤ 1 / 2)
    (hK : ∀ r i, ‖nativeStepRatio D g (K r i)‖ ≤ 1 / 2) :
    let R L := trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y L t))
      (fun t => (nativeOutgoingProbe D g w L t).comp
        (LinearMap.fst ℂ (Alg (irDim (packet7InitialRadius D) L))
          (Alg (irDim (packet7InitialRadius D) L))))
      (fun t => (nativeSourceUnit D g w L t, (0 : Alg (irDim (packet7InitialRadius D) L))))
    let U₀ L := nativeReceivingRemainder D g w L
    let T L := nativeReceivingTransfer D g L
    let emit L := scalarPart.comp (nativeReceivingMixed D g L j (Y L j))
    let terminal L := emit L (sourceRemainderEvolution (U₀ L) k j (X L), 0)
    let seed L := emit L (0, sourceRemainderEvolution (T L) k j (H L))
    let join L t := emit L (0, sourceRemainderEvolution (T L) (t + 1) j
      ((R L t (sourceRemainderEvolution (U₀ L) k t (X L), 0)).2))
    let row (r : Bool ⊕ ℕ) (L : ℝ) :=
      match r with
      | Sum.inl false => terminal L
      | Sum.inl true => seed L
      | Sum.inr t => join L t
    let finite (r : Bool ⊕ ℕ) (L : ℝ) :=
      ∑ i : Fin 3, a r i * (((L : ℂ)^2)⁻¹ *
        ∑ m ∈ Fintype.piFinset (fun _ : Fin 1 => irModes (packet7InitialRadius D) L),
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (J r i)
            (nativeStepRatio D g (J r i)) (U r i) (adaptedMode L (m 0)) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (K r i)
            (nativeStepRatio D g (K r i)) (V r i)
            (adaptedMode L (m 0) + packet7C3WardPeriodicMode L (n L)))
    let plane (r : Bool ⊕ ℕ) :=
      ∑ i : Fin 3, a r i * (((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
        ∫ x : Fin 1 → ℝ × ℝ,
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (J r i)
            (nativeStepRatio D g (J r i)) (U r i) (x 0) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (K r i)
            (nativeStepRatio D g (K r i)) (V r i) (x 0 + p))
    (∀ r L, row r L = finite r L) →
      (576 / (((packet7C3Parameters D).sqrtDisc)^2 * (2 * Real.pi)^2)) *
        ∑ i : Fin 3, ‖a (Sum.inl false) i‖ *
          decay (1 / 4) ^ (J (Sum.inl false) i - K (Sum.inl false) i) <
        A * decay (1 / 4) ^ (j - k) →
      (576 / (((packet7C3Parameters D).sqrtDisc)^2 * (2 * Real.pi)^2)) *
        ∑ i : Fin 3, ‖a (Sum.inl true) i‖ *
          decay (1 / 4) ^ (J (Sum.inl true) i - K (Sum.inl true) i) <
        B * decay (1 / 4) ^ (j - k) →
    (∀ t ∈ Ico k j,
      (576 / (((packet7C3Parameters D).sqrtDisc)^2 * (2 * Real.pi)^2)) *
        ∑ i : Fin 3, ‖a (Sum.inr t) i‖ *
          decay (1 / 4) ^ (J (Sum.inr t) i - K (Sum.inr t) i) <
        C * (s ^ (j - (t + 1)) * decay (1 / 4) ^ (t - k))) →
    ∀ᶠ L in atTop,
      ‖scalarPart (nativeReceivingMixed D g L j (Y L j)
        (sourceRemainderEvolution (R L) k j (X L, H L)))‖ ≤
        (A + B + C / (decay (1 / 4) * (1 - s / decay (1 / 4)))) *
          decay (1 / 4) ^ (j - k) := by
  intro R U₀ T emit terminal seed join row finite plane hrow hTerminalBudget
    hSeedBudget hJoinBudget
  let ι := Bool ⊕ ℕ
  have hRows := nativeReceivingHistoryRows_at_transfer_of_threeGroupExpansion
    (D := D) (g := g) (n := n) (p := p) (j := J) (k := K) (u := U) (v := V)
    (a := a) (row := row) hn hkj hJ hK (by
      intro r L
      simpa only [finite] using hrow r L)
  have hTerminal : ∀ᶠ L in atTop, ‖terminal L‖ ≤ A * decay (1 / 4) ^ (j - k) := by
    have h := (hRows (Sum.inl false)).2
      (A * decay (1 / 4) ^ (j - k)) hTerminalBudget
    simpa only [row, terminal] using h
  have hSeed : ∀ᶠ L in atTop, ‖seed L‖ ≤ B * decay (1 / 4) ^ (j - k) := by
    have h := (hRows (Sum.inl true)).2
      (B * decay (1 / 4) ^ (j - k)) hSeedBudget
    simpa only [row, seed] using h
  have hJoin : ∀ t ∈ Ico k j, ∀ᶠ L in atTop,
      ‖join L t‖ ≤ C * (s ^ (j - (t + 1)) * decay (1 / 4) ^ (t - k)) := by
    intro t ht
    have h := (hRows (Sum.inr t)).2
      (C * (s ^ (j - (t + 1)) * decay (1 / 4) ^ (t - k))) (hJoinBudget t ht)
    simpa only [row, join] using h
  change ∀ᶠ L in atTop,
    ‖emit L (sourceRemainderEvolution (R L) k j (X L, H L))‖ ≤
      (A + B + C / (decay (1 / 4) * (1 - s / decay (1 / 4)))) *
        decay (1 / 4) ^ (j - k)
  exact nativeReceivingMixed_evolution_eventually_le_of_join_bounds D g w hkj0 Y X H
    hs hsr hC hTerminal hSeed hJoin

/-- The three normalized receiving-moment rows inherit their common
moving-transfer limits from three-group shell expansions. Applying the
moment identity then gives the connected mixed plane limit. -/
theorem tendsto_nativeReceivingMixed_scalar_of_routedMomentRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (n : ℝ → ℤ × ℤ) (p : ℝ × ℝ)
    (X Y H : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (J K : Fin 3 → Fin 3 → ℕ)
    (U V : Fin 3 → Fin 3 → ℤˣ)
    (a : Fin 3 → Fin 3 → ℂ)
    (hVac : ∀ᶠ L in atTop, nativeReceivingVacuum D g L j ≠ 0)
    (hn : Tendsto (fun L => packet7C3WardPeriodicMode L (n L)) atTop (𝓝 p))
    (hkj : ∀ r i, K r i ≤ J r i)
    (hJ : ∀ r i, ‖nativeStepRatio D g (J r i)‖ ≤ 1 / 2)
    (hK : ∀ r i, ‖nativeStepRatio D g (K r i)‖ ≤ 1 / 2) :
    let prep (L : ℝ) (Z : Alg (irDim (packet7InitialRadius D) L)) :=
      substitute (rescaleEven (nativeDivisor D g j)⁻¹ Z)
    let μ (L : ℝ) := nativeReceivingMoment D g L j
    let joint (L : ℝ) := μ L (prep L (X L) * prep L (Y L) + prep L (H L))
    let first (L : ℝ) := μ L (prep L (X L))
    let second (L : ℝ) := μ L (prep L (Y L))
    let rJoint : Fin 3 := ⟨0, by omega⟩
    let rFirst : Fin 3 := ⟨1, by omega⟩
    let rSecond : Fin 3 := ⟨2, by omega⟩
    let row (r : Fin 3) (L : ℝ) :=
      if r = rJoint then joint L else if r = rFirst then first L else second L
    let finite (r : Fin 3) (L : ℝ) :=
      ∑ i : Fin 3, a r i * (((L : ℂ)^2)⁻¹ *
        ∑ m ∈ Fintype.piFinset (fun _ : Fin 1 => irModes (packet7InitialRadius D) L),
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (J r i)
            (nativeStepRatio D g (J r i)) (U r i) (adaptedMode L (m 0)) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (K r i)
            (nativeStepRatio D g (K r i)) (V r i)
            (adaptedMode L (m 0) + packet7C3WardPeriodicMode L (n L)))
    let plane (r : Fin 3) :=
      ∑ i : Fin 3, a r i * (((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
        ∫ x : Fin 1 → ℝ × ℝ,
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (J r i)
            (nativeStepRatio D g (J r i)) (U r i) (x 0) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (K r i)
            (nativeStepRatio D g (K r i)) (V r i) (x 0 + p))
    (∀ r L, row r L = finite r L) →
    Tendsto (fun L => scalarPart (nativeReceivingMixed D g L j (Y L) (X L, H L)))
      atTop (𝓝 (plane rJoint - plane rFirst * plane rSecond)) := by
  intro prep μ joint first second rJoint rFirst rSecond row finite plane hrow
  have hRows := nativeReceivingHistoryRows_at_transfer_of_threeGroupExpansion
    (D := D) (g := g) (n := n) (p := p) (j := J) (k := K) (u := U) (v := V)
    (a := a) (row := row) hn hkj hJ hK (by
      intro r L
      simpa only [finite] using hrow r L)
  have hJoint : Tendsto joint atTop (𝓝 (plane rJoint)) := by
    simpa [row, rJoint, rFirst, rSecond, plane] using (hRows rJoint).1
  have hFirst : Tendsto first atTop (𝓝 (plane rFirst)) := by
    simpa [row, rJoint, rFirst, rSecond, plane] using (hRows rFirst).1
  have hSecond : Tendsto second atTop (𝓝 (plane rSecond)) := by
    simpa [row, rJoint, rFirst, rSecond, plane] using (hRows rSecond).1
  simpa only [prep, μ, joint, first, second] using
    (tendsto_nativeReceivingMixed_scalar_of_moments D g j X Y H hVac
      hJoint hFirst hSecond)

/-- Strict margins above the routed plane budgets provide the three
moment bounds consumed by the receiving quarter-rate inequality. -/
theorem nativeReceivingMixed_scalar_eventually_le_of_routedMomentRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j b : ℕ)
    (n : ℝ → ℤ × ℤ) (p : ℝ × ℝ)
    (X Y H : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (J K : Fin 3 → Fin 3 → ℕ)
    (U V : Fin 3 → Fin 3 → ℤˣ)
    (a : Fin 3 → Fin 3 → ℂ)
    (hVac : ∀ᶠ L in atTop, nativeReceivingVacuum D g L j ≠ 0)
    {A B C : ℝ} (hC : 0 ≤ C)
    (hn : Tendsto (fun L => packet7C3WardPeriodicMode L (n L)) atTop (𝓝 p))
    (hkj : ∀ r i, K r i ≤ J r i)
    (hJ : ∀ r i, ‖nativeStepRatio D g (J r i)‖ ≤ 1 / 2)
    (hK : ∀ r i, ‖nativeStepRatio D g (K r i)‖ ≤ 1 / 2) :
    let prep (L : ℝ) (Z : Alg (irDim (packet7InitialRadius D) L)) :=
      substitute (rescaleEven (nativeDivisor D g j)⁻¹ Z)
    let μ (L : ℝ) := nativeReceivingMoment D g L j
    let joint (L : ℝ) := μ L (prep L (X L) * prep L (Y L) + prep L (H L))
    let first (L : ℝ) := μ L (prep L (X L))
    let second (L : ℝ) := μ L (prep L (Y L))
    let rJoint : Fin 3 := ⟨0, by omega⟩
    let rFirst : Fin 3 := ⟨1, by omega⟩
    let rSecond : Fin 3 := ⟨2, by omega⟩
    let row (r : Fin 3) (L : ℝ) :=
      if r = rJoint then joint L else if r = rFirst then first L else second L
    let finite (r : Fin 3) (L : ℝ) :=
      ∑ i : Fin 3, a r i * (((L : ℂ)^2)⁻¹ *
        ∑ m ∈ Fintype.piFinset (fun _ : Fin 1 => irModes (packet7InitialRadius D) L),
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (J r i)
            (nativeStepRatio D g (J r i)) (U r i) (adaptedMode L (m 0)) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (K r i)
            (nativeStepRatio D g (K r i)) (V r i)
            (adaptedMode L (m 0) + packet7C3WardPeriodicMode L (n L)))
    let plane (r : Fin 3) :=
      ∑ i : Fin 3, a r i * (((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
        ∫ x : Fin 1 → ℝ × ℝ,
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (J r i)
            (nativeStepRatio D g (J r i)) (U r i) (x 0) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (K r i)
            (nativeStepRatio D g (K r i)) (V r i) (x 0 + p))
    (∀ r L, row r L = finite r L) →
    (576 / (((packet7C3Parameters D).sqrtDisc)^2 * (2 * Real.pi)^2)) *
        ∑ i : Fin 3, ‖a rJoint i‖ *
          decay (1 / 4) ^ (J rJoint i - K rJoint i) < A * decay (1 / 4) ^ (j - b) →
    (576 / (((packet7C3Parameters D).sqrtDisc)^2 * (2 * Real.pi)^2)) *
        ∑ i : Fin 3, ‖a rFirst i‖ *
          decay (1 / 4) ^ (J rFirst i - K rFirst i) < B * decay (1 / 4) ^ (j - b) →
    (576 / (((packet7C3Parameters D).sqrtDisc)^2 * (2 * Real.pi)^2)) *
        ∑ i : Fin 3, ‖a rSecond i‖ *
          decay (1 / 4) ^ (J rSecond i - K rSecond i) < C →
    ∀ᶠ L in atTop,
      ‖scalarPart (nativeReceivingMixed D g L j (Y L) (X L, H L))‖ ≤
        (A + B * C) * decay (1 / 4) ^ (j - b) := by
  intro prep μ joint first second rJoint rFirst rSecond row finite plane hrow
    hJointBudget hFirstBudget hSecondBudget
  have hRows := nativeReceivingHistoryRows_at_transfer_of_threeGroupExpansion
    (D := D) (g := g) (n := n) (p := p) (j := J) (k := K) (u := U) (v := V)
    (a := a) (row := row) hn hkj hJ hK (by
      intro r L
      simpa only [finite] using hrow r L)
  have hJoint : ∀ᶠ L in atTop, ‖joint L‖ ≤ A * decay (1 / 4) ^ (j - b) := by
    have h := (hRows rJoint).2 (A * decay (1 / 4) ^ (j - b)) hJointBudget
    simpa [row, rJoint, rFirst, rSecond] using h
  have hFirst : ∀ᶠ L in atTop, ‖first L‖ ≤ B * decay (1 / 4) ^ (j - b) := by
    have h := (hRows rFirst).2 (B * decay (1 / 4) ^ (j - b)) hFirstBudget
    simpa [row, rJoint, rFirst, rSecond] using h
  have hSecond : ∀ᶠ L in atTop, ‖second L‖ ≤ C := by
    have h := (hRows rSecond).2 C hSecondBudget
    simpa [row, rJoint, rFirst, rSecond] using h
  simpa only [prep, μ, joint, first, second] using
    (nativeReceivingMixed_scalar_eventually_le_of_moment_bounds D g j b X Y H hVac hC
      hJoint hFirst hSecond)

end TiltedIsing.Impl.Reference.Packet7R1

end
