-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticColorReadout
import Mathlib.Tactic

/-! # Signed contraction with a prescribed phase -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. In the actual retained degree-two choice, collapsing
the marked word changes the contraction positions and the Fourier probes.
This identity keeps the phase as an explicit scalar while transporting the
signed contraction. Both terms use the same ordered occurrence family. -/
theorem witnessEndpoint_sampledQuadraticChoice_sub_anchor_withPhase_eq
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
    (anchor : Q[Γ])
    (phase : ℂ) :
    let g i := (f i).val + 2
    let slot := jetKernelOneStepInputEnum g
    let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (profile i j))
    let k := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (hk : k = 2) (hb : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily g) σ
    let coord j := slot.symm (σ j)
    let atAnchor (i : Fin (r + 1)) (j : Fin (g i)) :=
      ((y i j).1, if i = root then anchor else (y i j).2)
    let z j := y (coord j).1 (coord j).2
    let z₀ j := atAnchor (coord j).1 (coord j).2
    let M (v : Fin (q + q + k) → JetLeg × Q[Γ]) :=
      C.submatrix (fun i : Fin q => b (v (Fin.castAdd k (Fin.castAdd q i))))
        (fun i : Fin q => w (v (Fin.castAdd k (Fin.natAdd q i))))
    let signed (v : Fin (q + q + k) → JetLeg × Q[Γ]) :=
      renormalizedVertexCumulant a (M v) *
        witnessEndpointSampledOrderedPair Γ τ p₀ p₁
          (fun i : Fin 2 => v (Fin.natAdd (q + q) (Fin.cast hk.symm i)))
    let term (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
      (v : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]) :=
      topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ C b w
        (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
        c mark root ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, v⟩))
    let p (i : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ d :=
      ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
    let coefficient := ∏ i, if i = root then mark (p i) else c (p i)
    term c mark y - coefficient * (phase⁻¹ * term (fun _ => 1) (fun _ => 1) atAnchor) =
      coefficient * (t ^ 2 * signed z) - coefficient * (t ^ 2 * (phase⁻¹ * signed z₀)) := by
  intro g slot role k q hk hb σ a coord atAnchor z z₀ M signed term p coefficient
  have hy₀ (i : Fin (r + 1)) (j : Fin (g i)) :
      decide ((atAnchor i j).1.1.val % 2 = 0) = profile i j := hy i j
  have h := witnessEndpoint_sampledQuadraticChoice_eq_cumulant_of_color
    Γ τ p₀ p₁ C b w c mark root t f hf e S profile y hy hk hb
  have h₀ := witnessEndpoint_sampledQuadraticChoice_eq_cumulant_of_color
    Γ τ p₀ p₁ C b w (fun _ => 1) (fun _ => 1) root t f hf e S profile atAnchor hy₀ hk hb
  change term c mark y = coefficient * (t ^ 2 * signed z) at h
  change term (fun _ => 1) (fun _ => 1) atAnchor =
    (∏ i : Fin (r + 1), if i = root then (1 : ℂ) else 1) * (t ^ 2 * signed z₀) at h₀
  simp only [ite_self, Finset.prod_const_one, one_mul] at h₀
  rw [h, h₀]
  ring

end TiltedIsing.Impl.Transfer
