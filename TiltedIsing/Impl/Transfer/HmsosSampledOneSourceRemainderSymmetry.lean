-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExteriorPairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredPhasePairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhaseOperators
import Mathlib.Tactic

/-! # Exterior and origin transport of the outgoing contraction -/

public section

namespace TiltedIsing.Impl.RG

/-- Both the local marginal subtraction in the outgoing test and the
normal absolute position sum commute with addition of kernels. -/
theorem HmsosSampledSourceCenteredPairingAt.add
    {D : AdaptedInfraredCutoffData} {j : ℕ} {U V W Z : SourceRGRawKernel}
    (h₁ : HmsosSampledSourceCenteredPairingAt D j U W)
    (h₂ : HmsosSampledSourceCenteredPairingAt D j V Z) :
    HmsosSampledSourceCenteredPairingAt D j
      (sourceRGRawAdd U V) (sourceRGRawAdd W Z) := by
  intro k R φ hR hφ ψ
  obtain ⟨hs₁, he₁⟩ := h₁ k φ hR hφ
  obtain ⟨hs₂, he₂⟩ := h₂ k φ hR hφ
  simp only [sourceRGRawAdd, add_mul]
  refine ⟨fun α => ⟨(hs₁ α).1.add (hs₂ α).1, (hs₁ α).2.add (hs₂ α).2⟩, ?_⟩
  let T (K : SourceRGRawKernel) (α : Fin (2 * k + 2) → JetLeg) (x : Fin (2 * k + 2) → ℤ × ℤ) :=
    K (2 * k + 2) α x * ψ α x
  have hsum (K L : SourceRGRawKernel) (hK : ∀ α, Summable (T K α)) (hL : ∀ α, Summable (T L α)) :
      (∑ α, ∑' x, (T K α x + T L α x)) =
        (∑ α, ∑' x, T K α x) + ∑ α, ∑' x, T L α x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun α _ => (hK α).tsum_add (hL α))
  change (∑ α, ∑' x, (T U α x + T V α x)) = ∑ α, ∑' x, (T W α x + T Z α x)
  rw [hsum U V (fun α => (hs₁ α).1) (fun α => (hs₂ α).1),
    hsum W Z (fun α => (hs₁ α).2) (fun α => (hs₂ α).2)]
  exact congrArg₂ (· + ·) he₁ he₂

/-- Pairings with the same adapted tests compose. -/
theorem HmsosSampledSourceCenteredPairingAt.trans
    {D : AdaptedInfraredCutoffData} {j : ℕ} {U W Z : SourceRGRawKernel}
    (h₁ : HmsosSampledSourceCenteredPairingAt D j U W)
    (h₂ : HmsosSampledSourceCenteredPairingAt D j W Z) :
    HmsosSampledSourceCenteredPairingAt D j U Z := by
  intro k R φ hR hφ
  obtain ⟨hs₁, he₁⟩ := h₁ k φ hR hφ
  obtain ⟨hs₂, he₂⟩ := h₂ k φ hR hφ
  exact ⟨fun α => ⟨(hs₁ α).1, (hs₂ α).2⟩, he₁.trans he₂⟩

/-- Rephase both the kernel and its weighted state. -/
theorem sourceRGRawSourcePhaseIsometry_of_weightedCoordinates
    (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ) (κ ρ s : ℝ)
    (R : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      R (2 * i.1 + 2) i.2.1 i.2.2) :
    ∀ i, sourceRGRawSourcePhaseIsometry p u v i =
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
        sourceRGRawFermiPhase p u R (2 * i.1 + 2) i.2.1 i.2.2 := by
  intro i
  change v i * renormalizedLatticeCharacter (jetWordMomentum p i.2.1) u = _
  rw [hv i]
  simp only [sourceRGRawFermiPhase, mul_assoc]

/-- The same centered tests are represented after rephasing and
projecting the output. The weighted state is transformed by the
matching two operators, which preserves its operator bound. -/
theorem hmsosSampledOneSourceOutgoingRepresentative_of_fermiPhase_and_exteriorProjection
    (D : AdaptedInfraredCutoffData) (j : ℕ) {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (u : ℤ × ℤ)
    (P : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
    (hP : ∀ (κ ρ s : ℝ) (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace),
        (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
          U (2 * i.1 + 2) i.2.1 i.2.2) →
        ∀ i, P v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
          sourceRGRawExteriorProject U (2 * i.1 + 2) i.2.1 i.2.2)
    (U W : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hpair : HmsosSampledSourceCenteredPairingAt D j U W) :
    let U' := sourceRGRawFermiPhase D.shell.p u U
    let W' := sourceRGRawFermiPhase D.shell.p u W
    let v' := sourceRGRawSourcePhaseIsometry D.shell.p u v
    let R := sourceRGRawExteriorProject W'
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j)
    SourceRGRawExteriorField U' →
    (∀ k α, Summable (U' (2 * k + 2) α)) →
    (∀ i, v i = (w i : ℂ) * W (2 * i.1 + 2) i.2.1 i.2.2) →
    HmsosSampledSourceCenteredPairingAt D j U' R ∧
    (∀ i, P v' i = (w i : ℂ) * R (2 * i.1 + 2) i.2.1 i.2.2) ∧
    SourceRGRawExteriorField R ∧
    ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, R n α x = 0 := by
  intro U' W' v' R w hU hrows hv
  have hcoord := sourceRGRawSourcePhaseIsometry_of_weightedCoordinates D.shell.p u κ ρ
    (infraredScale D.shell j) W v hv
  refine ⟨hmsosSampledSourceCenteredPairingAt_exteriorProject D j U' W' hU hrows
      (HmsosSampledSourceCenteredPairingAt.fermiPhase hpair _ u) hκ hρ v' hcoord,
    hP κ ρ (infraredScale D.shell j) W' v' hcoord, sourceRGRawExteriorProject_exterior W', ?_⟩
  intro n hn α x
  exact ite_eq_right (fun h => by obtain ⟨k, hk⟩ := h.1; exact hn k hk)

end TiltedIsing.Impl.RG
