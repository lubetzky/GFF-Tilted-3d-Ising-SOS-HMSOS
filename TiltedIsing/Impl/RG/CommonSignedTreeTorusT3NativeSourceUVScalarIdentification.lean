-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVBulkReadout
import Mathlib.Tactic

/-! # Identify the two UV exhaustions in the native source readout -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Filter Packet3 Lozenge
open scoped ENNReal Topology

local instance uvScalarIdentificationFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem uv_windowLimit_tendsto_of_prod {I J : Type*} {A : Filter I} {B : Filter J}
    [B.NeBot] (f : I × J → ℂ) (g : I → ℂ) (c : ℂ)
    (hprod : Tendsto f (A ×ˢ B) (𝓝 c))
    (hsection : ∀ᶠ i in A, Tendsto (fun j => f (i,j)) B (𝓝 (g i))) :
    Tendsto g A (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := Metric.tendsto_nhds.mp hprod (ε / 2) (half_pos hε)
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.mp h
  filter_upwards [hp,hsection] with i hi hlim
  have hb : ∀ᶠ j in B, dist (f (i,j)) c ≤ ε / 2 :=
    hq.mono (fun j hj => (hpq hi hj).le)
  have hClosed : g i ∈ Metric.closedBall c (ε / 2) :=
    Metric.isClosed_closedBall.mem_of_tendsto hlim hb
  exact (Metric.mem_closedBall.mp hClosed).trans_lt (half_lt_self hε)

/-- The original-position bare coefficient equals the UV Taylor
readout once the two scalar pieces are exhausted on the same windows.
The correction is kept signed through the section limit and the
Taylor readout uses the same permutations on each labelled subword. -/
theorem uvSource_taylor_eq_bare_of_scalarExhaustions
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {C : ℝ} (hC : 0 < C)
    (hCorr : ∀ {j : ℕ}, 0 < j → ∀ e : Fin j → CoefficientRgEdge,
      ‖connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
        (fun | [] => T.outerInput.value
             | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs))
        (List.ofFn e)‖ ≤ C^j)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    {I J : Type*} {A : Filter I} {B : Filter J} [A.NeBot] [B.NeBot]
    (bare outer : I → ℂ) (correction : Equiv.Perm (Fin (m+1)) → I × J → ℂ) (b : ℂ)
    (hBare : Tendsto bare A (𝓝 b))
    (hOuter : Tendsto outer A
      (𝓝 (coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource T.bulk E) e)))
    (hSite : ∀ τ, ∀ᶠ i in A, Tendsto (fun j => correction τ (i,j)) B (𝓝 (bare i - outer i)))
    (hRows : ∀ τ, Tendsto (correction τ) (A ×ˢ B)
      (𝓝 (connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
        (fun | [] => T.outerInput.value
             | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs))
        (List.ofFn (Subtype.val ∘ e ∘ τ))))) :
    coefficientRgSourceTaylorReadout (T.uvSource (E := E)) e = b := by
  let o := coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource T.bulk E) e
  let row (τ : Equiv.Perm (Fin (m+1))) :=
    connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
      (fun | [] => T.outerInput.value
           | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs))
      (List.ofFn (Subtype.val ∘ e ∘ τ))
  have hRow (τ : Equiv.Perm (Fin (m+1))) : row τ = b - o :=
    tendsto_nhds_unique
      (uv_windowLimit_tendsto_of_prod (correction τ) (fun i => bare i - outer i) _ (hRows τ) (hSite τ))
      (hBare.sub hOuter)
  rw [T.uvSource_taylor_eq_outer_add_orderedAverage_of_correctionBound σ hσ hMarked hC hCorr e]
  change o + ((m+1).factorial : ℂ)⁻¹ * (∑ τ, row τ) = b
  simp_rw [hRow]
  have hFact : ((m+1).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (m+1)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hFact, one_mul]
  abel

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
