-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSignedQuadratic
public import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # A coordinate-independent occurrence family for each signed colour sector -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Within a fixed colour profile, the actual
degree-two readout uses a single signed occurrence family for all
site assignments, including the assignment with the marked fields
at the anchor. The family is determined by the retained selection
and colour profile before choosing positions and derivative labels. -/
theorem witnessEndpoint_sampledQuadraticChoice_eq_cumulant_of_color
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
    (hy : ∀ i j, decide ((y i j).1.1.val % 2 = 0) = profile i j) :
    let g i := (f i).val + 2
    let slot := jetKernelOneStepInputEnum g
    let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (profile i j))
    let k := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (hk : k = 2) (hb : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily g) σ
    let z j := y (slot.symm (σ j)).1 (slot.symm (σ j)).2
    let M := C.submatrix (fun i : Fin q => b (z (Fin.castAdd k (Fin.castAdd q i))))
      (fun i : Fin q => w (z (Fin.castAdd k (Fin.natAdd q i))))
    let l (i : Fin 2) := z (Fin.natAdd (q + q) (Fin.cast hk.symm i))
    let p (i : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ d :=
      ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
    topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ C b w
      (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
      c mark root ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩)) =
      (∏ i, if i = root then mark (p i) else c (p i)) *
        (t ^ 2 * (renormalizedVertexCumulant a M * witnessEndpointSampledOrderedPair Γ τ p₀ p₁ l)) := by
  intro g slot role k q
  let coord j := y (slot.symm j).1 (slot.symm j).2
  let actualRole := firstTreeChoiceRole (fun j => decide ((coord j).1.1.val % 2 = 0))
    ((Finset.univ.sigma fun i => (S i).val).map slot.toEmbedding)ᶜ
  have hrole : actualRole = role := by
    exact (finiteVolumeBBF_choiceRole_eq_inputRole S (fun i j => (y i j).1)).trans
      (finiteVolumeBBF_inputRole_eq_of_color S (fun i j => (y i j).1) profile hy)
  let P (role : Fin (Fintype.card (JetKernelOneStepInputSlots g)) → FirstTreeFieldRole) : Prop :=
    let k := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (hk : k = 2) (hb : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily g) σ
    let z j := y (slot.symm (σ j)).1 (slot.symm (σ j)).2
    let M := C.submatrix (fun i : Fin q => b (z (Fin.castAdd k (Fin.castAdd q i))))
      (fun i : Fin q => w (z (Fin.castAdd k (Fin.natAdd q i))))
    let l (i : Fin 2) := z (Fin.natAdd (q + q) (Fin.cast hk.symm i))
    let p (i : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ d :=
      ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
    topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ C b w
      (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
      c mark root ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩)) =
      (∏ i, if i = root then mark (p i) else c (p i)) *
        (t ^ 2 * (renormalizedVertexCumulant a M * witnessEndpointSampledOrderedPair Γ τ p₀ p₁ l))
  have h : P actualRole :=
    witnessEndpoint_sampledQuadraticChoice_eq_cumulant Γ τ p₀ p₁ C b w c mark root t f hf e S y
  exact (congrArg P hrole).mp h

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Incomplete contraction colours contribute zero
to the signed degree-two sum. This allows the exact sample to be
partitioned by balanced colour sectors. -/
theorem witnessEndpoint_sampledQuadraticChoice_eq_zero_of_unbalanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (v : JetLeg × Q[Γ] → GeneratorSpace 1)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (root : Fin (r + 1)) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * d))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (hn :
      let role := jetKernelOneStepInputRole S (fun i j => (y i j).1)
      firstTreeRoleCount role .fastWhite ≠ firstTreeRoleCount role .fastBlack) :
    topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l)
      c mark root ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩)) = 0 := by
  rw [finiteVolumeBBFSiteWordSelectionEquiv_symm_apply]
  let p (i : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ d :=
    ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
  have h := witnessEndpoint_sampledQuadraticChoice_eq Γ C b w v c mark root t
    ⟨p, fun i => (S i).val⟩
  dsimp only at h
  simp only [p, Equiv.apply_symm_apply] at h
  have hn' := hn
  dsimp only at hn'
  rw [← finiteVolumeBBF_choiceRole_eq_inputRole S (fun i j => (y i j).1)] at hn'
  refine h.trans ?_
  split_ifs with hk hb
  · exact (hn' hb).elim
  · rfl
  · rfl

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The ordered positions in a signed colour
sector agree with the original order inside every complete word.
Transport of the marked coefficient and its weight therefore uses
the same coordinates, including repeated field labels or sites. -/
theorem witnessEndpoint_sampledColorWordCoordinates
    {r : ℕ} (d : JetKernelOneStepColorDatum r) {Y : Type*}
    (y : (i : Fin r) → Fin (d.degree i + 2) → Y) :
    let f i := d.degree i + 2
    let slot := jetKernelOneStepInputEnum f
    let role := jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
    let σ := firstTreeBalancedRoleEnum role d.balanced
    let z k := y (slot.symm (σ k)).1 (slot.symm (σ k)).2
    ∀ i j, z ((d.family.words i).get j) = y i (Fin.cast (d.length i) j) := by
  intro f slot role σ z i j
  have hw : (d.family.words i).get j = σ.symm (slot ⟨i, Fin.cast (d.length i) j⟩) := by
    rw [List.get_eq_getElem]
    change ((List.ofFn (fun k : Fin (f i) => slot ⟨i, k⟩)).map σ.symm)[j.val]'(by
      rw [List.length_map, List.length_ofFn]
      exact (Fin.cast (d.length i) j).isLt) = _
    simp only [List.getElem_map, List.getElem_ofFn]
    rfl
  rw [hw]
  change (fun p : JetKernelOneStepInputSlots f => y p.1 p.2)
    (slot.symm (σ (σ.symm (slot ⟨i, Fin.cast (d.length i) j⟩)))) = _
  rw [σ.apply_symm_apply, slot.symm_apply_apply]

end TiltedIsing.Impl.Transfer
