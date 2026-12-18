-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticAssembly
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Signed quadratic readout in the ordered occurrence coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The difference of the two possible orders of the external black
and white probes, with the sign induced by their original order. -/
@[expose] noncomputable def witnessEndpointSampledOrderedPair
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (l : Fin 2 → JetLeg × Q[Γ]) : ℂ :=
  let black i := (l i).1.1.val % 2 = 0
  let B i := finiteVolumeBBFGridBlack Γ τ (finiteVolumeBBFSiteLeg Γ (l i)) p₀
  let W i := finiteVolumeBBFGridWhite Γ τ (finiteVolumeBBFSiteLeg Γ (l i)) p₁
  (if black 0 ∧ ¬ black 1 then B 0 * W 1 else 0) -
    (if ¬ black 0 ∧ black 1 then B 1 * W 0 else 0)

private theorem witnessEndpoint_sampledQuadraticForest_eq_cumulant
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    {r q k : ℕ} (hk : k = 2)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + k))
    (ha : ∀ i, Even (a.words i).length) (M : Matrix (Fin q) (Fin q) ℂ)
    (z : Fin k → JetLeg × Q[Γ]) :
    gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors k) M
        (renormalizedExternalMonomial k) *
        (Matrix.of fun (i j : Fin 2) =>
          witnessEndpointSampledPairProbe Γ τ p₀ p₁ (z (Fin.cast hk.symm i)) j).det =
      renormalizedVertexCumulant a M *
        witnessEndpointSampledOrderedPair Γ τ p₀ p₁ (z ∘ Fin.cast hk.symm) := by
  subst k
  rw [← renormalizedVertexCumulant_eq_forest a ha M]
  congr 1
  exact witnessEndpoint_sampledPairProbe_det Γ τ p₀ p₁ z

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The actual degree-two marked summand at one
balanced selection is the signed Gaussian cumulant times the two
ordered Fourier probes. The site-word coefficients and outgoing
normalization are those of the original summand. -/
theorem witnessEndpoint_sampledQuadraticChoice_eq_cumulant
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (root : Fin (r + 1)) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * d))
    (hf : ∀ i, Even ((f i).val + 2))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) :
    let p (i : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ d :=
      ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
    let g i := (f i).val + 2
    let slot := jetKernelOneStepInputEnum g
    let coord j := y (slot.symm j).1 (slot.symm j).2
    let role := firstTreeChoiceRole (fun j => decide ((coord j).1.1.val % 2 = 0))
      ((Finset.univ.sigma fun i => (S i).val).map slot.toEmbedding)ᶜ
    let k := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (hk : k = 2) (hb : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily g) σ
    let z := coord ∘ σ
    let M := C.submatrix (fun i : Fin q => b (z (Fin.castAdd k (Fin.castAdd q i))))
      (fun i : Fin q => w (z (Fin.castAdd k (Fin.natAdd q i))))
    let l (i : Fin 2) := z (Fin.natAdd (q + q) (Fin.cast hk.symm i))
    topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ C b w
      (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
      c mark root ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩)) =
      (∏ i, if i = root then mark (p i) else c (p i)) *
        (t ^ 2 * (renormalizedVertexCumulant a M * witnessEndpointSampledOrderedPair Γ τ p₀ p₁ l)) := by
  intro p g slot coord role k q hk hb σ a z M l
  have h := witnessEndpoint_sampledQuadraticChoice_eq Γ C b w
    (witnessEndpointSampledPairProbe Γ τ p₀ p₁) c mark root t ⟨p, fun i => (S i).val⟩
  dsimp only at h
  simp only [p, Equiv.apply_symm_apply] at h
  change _ = (if hk' : k = 2 then
    if hb' : firstTreeRoleCount role .fastWhite = q then
      ((∏ i, if i = root then mark (p i) else c (p i)) *
        gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors k) M
          (renormalizedExternalMonomial k) * t ^ k) *
        (Matrix.of fun (i j : Fin 2) =>
          witnessEndpointSampledPairProbe Γ τ p₀ p₁ (z (Fin.natAdd (q + q) (Fin.cast hk'.symm i))) j).det
    else 0 else 0) at h
  rw [finiteVolumeBBFSiteWordSelectionEquiv_symm_apply, h,
    dite_eq_left hk, dite_eq_left hb]
  have ha (i : Fin (r + 1)) : Even (a.words i).length := by
    apply firstTreeOccurrenceRelabel_even _ _ (fun i => ?_)
    simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, g] using hf i
  have hc := witnessEndpoint_sampledQuadraticForest_eq_cumulant Γ τ p₀ p₁ hk a ha M
    (fun i => z (Fin.natAdd (q + q) i))
  have ht : t ^ k = t ^ 2 := congrArg (t ^ ·) hk
  rw [ht]
  calc
    _ = (∏ i, if i = root then mark (p i) else c (p i)) *
        (t ^ 2 * (gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors k) M
          (renormalizedExternalMonomial k) *
          (Matrix.of fun (i j : Fin 2) =>
            witnessEndpointSampledPairProbe Γ τ p₀ p₁
              (z (Fin.natAdd (q + q) (Fin.cast hk.symm i))) j).det)) := by ring
    _ = _ := by rw [hc]; rfl

end TiltedIsing.Impl.Transfer
