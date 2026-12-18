-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticColorReadout
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticProfileTransport
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticSignedDefect
import Mathlib.Tactic

/-! # Vanishing profiles in the marked quadratic displacement sum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. A retained choice and its collapsed version both
vanish in an unbalanced contraction profile. The collapse preserves the
colour in each original slot. -/
theorem witnessEndpoint_sampledQuadraticChoice_sub_anchor_eq_zero_of_unbalanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (v : JetLeg × Q[Γ] → GeneratorSpace 1)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (root : Fin (r + 1)) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * d))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (anchor : Q[Γ]) (p : ℂ)
    (hn :
      let role := jetKernelOneStepInputRole S (fun i j => (y i j).1)
      firstTreeRoleCount role .fastWhite ≠ firstTreeRoleCount role .fastBlack) :
    let atAnchor (i : Fin (r + 1)) (j : Fin ((f i).val + 2)) :=
      ((y i j).1, if i = root then anchor else (y i j).2)
    let term (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
      (z : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) :=
      topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l)
        c mark root ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, z⟩))
    term c mark y - p * term (fun _ => 1) (fun _ => 1) atAnchor = 0 := by
  intro atAnchor term
  have h := witnessEndpoint_sampledQuadraticChoice_eq_zero_of_unbalanced Γ C b w v c mark root t f e S y hn
  have h₀ := witnessEndpoint_sampledQuadraticChoice_eq_zero_of_unbalanced Γ C b w v
    (fun _ => 1) (fun _ => 1) root t f e S atAnchor hn
  change term c mark y = 0 at h
  change term (fun _ => 1) (fun _ => 1) atAnchor = 0 at h₀
  rw [h, h₀, mul_zero, sub_zero]

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. If both retained slots in a balanced profile
have the same colour, the signed quadratic probes vanish before and
after collapsing the marked word. -/
theorem witnessEndpoint_sampledQuadraticChoice_sub_anchor_eq_zero_of_sameColor
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (root : Fin (r + 1)) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * d))
    (hf : ∀ i, Even ((f i).val + 2))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (profile : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (hy : ∀ i j, decide ((y i j).1.1.val % 2 = 0) = profile i j)
    (anchor : Q[Γ]) (phase : ℂ) :
    let g i := (f i).val + 2
    let slot := jetKernelOneStepInputEnum g
    let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (profile i j))
    let k := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (hk : k = 2) (hb : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hb
    let ext (i : Fin 2) := slot.symm (σ (Fin.natAdd (q + q) (Fin.cast hk.symm i)))
    profile (ext 0).1 (ext 0).2 = profile (ext 1).1 (ext 1).2 →
    let atAnchor (i : Fin (r + 1)) (j : Fin (g i)) :=
      ((y i j).1, if i = root then anchor else (y i j).2)
    let term (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
      (z : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]) :=
      topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ C b w
        (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l) c mark root
        ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, z⟩))
    let coefficient := ∏ i, let p : FiniteVolumeBBFSiteWordIndex Γ d :=
      ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
      if i = root then mark p else c p
    term c mark y - coefficient * (phase⁻¹ * term (fun _ => 1) (fun _ => 1) atAnchor) = 0 := by
  intro g slot role k q hk hb σ ext hc atAnchor term coefficient
  let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily g) σ
  let pair (v : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]) (j : Fin 2) := v (ext j).1 (ext j).2
  have hColor (i : Fin 2) : decide ((pair y i).1.1.val % 2 = 0) = profile (ext i).1 (ext i).2 :=
    hy (ext i).1 (ext i).2
  have hSame : ((pair y 0).1.1.val % 2 = 0) ↔ ((pair y 1).1.1.val % 2 = 0) := by
    have hdec := (hColor 0).trans (hc.trans (hColor 1).symm)
    constructor
    · intro h
      exact of_decide_eq_true (hdec.symm.trans (decide_eq_true h))
    · intro h
      exact of_decide_eq_true (hdec.trans (decide_eq_true h))
  have h₁ := witnessEndpoint_sampledOrderedPair_eq_zero_of_sameColor Γ τ p₀ p₁ (pair y) hSame
  have h₀ := witnessEndpoint_sampledOrderedPair_eq_zero_of_sameColor Γ τ p₀ p₁ (pair atAnchor) hSame
  let mat (v : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]) :=
    let z j := v (slot.symm (σ j)).1 (slot.symm (σ j)).2
    C.submatrix (fun i : Fin q => b (z (Fin.castAdd k (Fin.castAdd q i))))
      (fun i : Fin q => w (z (Fin.castAdd k (Fin.natAdd q i))))
  let signed v := renormalizedVertexCumulant a (mat v) * witnessEndpointSampledOrderedPair Γ τ p₀ p₁ (pair v)
  have heq := witnessEndpoint_sampledQuadraticChoice_sub_anchor_withPhase_eq Γ τ p₀ p₁ C b w
    c mark root t f hf e S profile y hy anchor phase hk hb
  change _ = coefficient * (t ^ 2 * signed y) - coefficient * (t ^ 2 * (phase⁻¹ * signed atAnchor)) at heq
  refine heq.trans ?_
  dsimp only [signed]
  rw [h₁, h₀]
  simp only [mul_zero, sub_zero]

end TiltedIsing.Impl.Transfer
