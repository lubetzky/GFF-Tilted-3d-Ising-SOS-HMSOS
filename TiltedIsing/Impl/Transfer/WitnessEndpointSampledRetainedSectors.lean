-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumFlatMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedWeights
import TiltedIsing.Impl.RG.FirstTreesPatchCovariance

/-! # Spatial reindexing of retained colour sectors -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- For fixed input degrees, retained choices and ordered colour mask,
the original site assignments reindex into the complete-word family of
the rooted estimate. The nonnegative weight reads the same surviving
legs in the same order before and after this change of variables
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedColour_flat_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    {r : ℕ} (f : Fin (r + 1) → ℕ)
    (b : (i : Fin (r + 1)) → Fin (f i + 2) → Bool)
    (S : (i : Fin (r + 1)) → Finset (Fin (f i + 2)))
    (U : (i : Fin (r + 1)) → (Fin (f i + 2) → JetLeg × Q[Γ]) → ℂ) :
    let slot := (jetKernelOneStepInputEnum (fun i => f i + 2)).symm
    let fast := ((Finset.univ.sigma S).map slot.symm.toEmbedding)ᶜ
    let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) fast
    let n := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (hb : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => f i + 2)) σ
    let hlen (i : Fin (r + 1)) : (a.words i).length = f i + 2 := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → Q[Γ]) :=
      U i (fun j => (α (Fin.cast (hlen i).symm j), x (Fin.cast (hlen i).symm j)))
    let good (y : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      (∀ i : Fin q, (y (Fin.castAdd n (Fin.castAdd q i))).1.1.val % 2 = 0) ∧
      (∀ i : Fin q, (y (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 1)
    let C (y : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      jetKernelOneStepCovariance (fun l m => finiteVolumeBBFGridPairing Γ τ g
        (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)) (fun i => y (Fin.castAdd n i))
    let Y := (i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × Q[Γ]
    let coord (y : Y) j := y (slot (σ j)).1 (slot (σ j)).2
    ∀ V : (Fin n → JetLeg × Q[Γ]) → ℝ, (∀ out, 0 ≤ V out) →
    (∑ y ∈ Finset.univ.filter (fun y : Y =>
      ∀ i j, decide ((y i j).1.1.val % 2 = 0) = b i j),
      V (fun i => coord y (Fin.natAdd (q + q) i)) *
        ‖((r + 1).factorial : ℂ)⁻¹ * ((∏ i, U i (y i)) *
        renormalizedVertexCumulant a (C (coord y)))‖) ≤
    ∑ y ∈ Finset.univ.filter good,
      V (fun i => y (Fin.natAdd (q + q) i)) *
        ‖((r + 1).factorial : ℂ)⁻¹ *
          (jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a (C y))‖ := by
  intro slot fast role n q hb σ a hlen K good C Y coord V hV
  let E : Y ≃ (Fin (q + q + n) → JetLeg × Q[Γ]) :=
    witnessLastModeVacuumWordEquiv a f hlen
  have hget (i : Fin (r + 1)) (j : Fin (f i + 2)) :
      (a.words i).get (Fin.cast (hlen i).symm j) = σ.symm (slot.symm ⟨i, j⟩) := by
    simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn,
      Fin.val_cast, slot]
    rfl
  have hread (y : Y) (i : Fin (r + 1)) (j : Fin (f i + 2)) :
      E y (σ.symm (slot.symm ⟨i, j⟩)) = y i j := by
    have h := witnessLastMode_vacuumOccurrenceWords_get a f hlen i j (y i j).2 ⟨y, rfl⟩ i j
    change E y ((a.words i).get (Fin.cast (hlen i).symm j)) = y i j at h
    rwa [hget] at h
  have hcoord (y : Y) : E y = coord y := by
    funext j
    simpa only [coord, Sigma.eta, slot.symm_apply_apply, σ.symm_apply_apply] using
      hread y (slot (σ j)).1 (slot (σ j)).2
  have hprod (y : Y) :
      jetKernelOneStepInputProduct a K (E y) = ∏ i, U i (y i) := by
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro i _
    unfold K
    apply congrArg (U i)
    funext j
    change E y ((a.words i).get (Fin.cast (hlen i).symm j)) = y i j
    rw [hget, hread]
  have hgood (y : Y) (hy : ∀ i j, decide ((y i j).1.1.val % 2 = 0) = b i j) :
      good (E y) := by
    rw [hcoord]
    constructor
    · intro i
      have h := firstTreeBalancedRoleEnum_black role hb i
      change role (σ (Fin.castAdd n (Fin.castAdd q i))) = .fastBlack at h
      have hcolour := firstTreeChoiceRole_black_colour (fun j => b (slot j).1 (slot j).2) fast _ h
      simpa only [coord, ← hy, decide_eq_true_eq] using hcolour
    · intro i
      have h := firstTreeBalancedRoleEnum_white role hb i
      change role (σ (Fin.castAdd n (Fin.natAdd q i))) = .fastWhite at h
      have h' : ¬ (coord y (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 0 := by
        have hcolour := firstTreeChoiceRole_white_colour (fun j => b (slot j).1 (slot j).2) fast _ h
        simpa only [coord, ← hy, decide_eq_false_iff_not] using hcolour
      change (coord y (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 1
      omega
  let M (z : Fin (q + q + n) → JetLeg × Q[Γ]) :=
    V (fun i => z (Fin.natAdd (q + q) i)) *
      ‖((r + 1).factorial : ℂ)⁻¹ *
        (jetKernelOneStepInputProduct a K z * renormalizedVertexCumulant a (C z))‖
  calc
    _ = ∑ y ∈ Finset.univ.filter (fun y : Y =>
        ∀ i j, decide ((y i j).1.1.val % 2 = 0) = b i j), M (E y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← hcoord y]
      simp only [M, hprod]
    _ ≤ _ := by
      rw [← Finset.sum_image (fun x _ y _ h => E.injective h)]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => mul_nonneg (hV _) (norm_nonneg _))
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood y (Finset.mem_filter.mp hy).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Read the signed coefficient of an actual surviving choice as the
complete-word cumulant used in the rooted spatial estimate
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedRow_eq_cumulant_of_balanced_fast
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1)) (t : ℂ)
    (a : Σ u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((u i).1.val + 2))) :
  let f i := (a.1 i).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let coord k := finiteVolumeBBFSiteWordCoordinates Γ _ (a.1 (slot.symm k).1).2 (slot.symm k).2
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let role := firstTreeChoiceRole (black ∘ coord)
    ((Finset.univ.sigma a.2).map slot.toEmbedding)ᶜ
  let k := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  ∀ (_he : ∀ i, Even (f i)) (_hk : ¬ (k = 0 ∨ 2 * n < k))
    (hb : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hb
    let b' (i : Fin q) := b (coord (σ (Fin.castAdd k (Fin.castAdd q i))))
    let w' (i : Fin q) := w (coord (σ (Fin.castAdd k (Fin.natAdd q i))))
    let out (i : Fin k) := coord (σ (Fin.natAdd (q + q) i))
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    ∀ (htwo : 2 ≤ k) (hcap : k ≤ 2 * n),
    witnessEndpointSampledRetainedRow Γ C b w c mark root t a =
      some (sampledRetainedSiteWordIndex Γ htwo hcap out,
        (∏ i, if i = root then mark (a.1 i) else c (a.1 i)) *
          renormalizedVertexCumulant A (C.submatrix b' w') * t ^ k) := by
  intro f slot coord black role k q he hk hb σ b' w' out A htwo hcap
  have hLen (i : Fin (r + 1)) : (A.words i).length = f i := by
    simp only [A, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
  have hEven (i : Fin (r + 1)) : Even (A.words i).length := (hLen i).symm ▸ he i
  rw [renormalizedVertexCumulant_eq_forest A hEven]
  unfold witnessEndpointSampledRetainedRow
  rw [dite_eq_left he, dite_eq_right hk, dite_eq_left hb]

/-- A weight on complete ordered site coordinates is read at the actual
retained sites after encoding or decoding the outgoing row. The arity
and the zeroth surviving site are unchanged by the encoding. -/
theorem witnessEndpoint_sampledRetainedSiteWordIndex_weight
    (Γ : AddSubgroup (ℤ × ℤ)) {k n : ℕ} (htwo : 2 ≤ k) (hcap : k ≤ 2 * n)
    (out : Fin k → JetLeg × Q[Γ]) (W : ∀ l : ℕ, (Fin l → JetLeg × Q[Γ]) → ℝ) :
    let i := sampledRetainedSiteWordIndex Γ htwo hcap out
    W (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) = W k out := by
  intro i
  let l : Fin (2 * n) := ⟨k - 2, by omega⟩
  have hl : l.val + 2 = k := by dsimp only [l]; omega
  change W (l.val + 2) ((finiteVolumeBBFSiteWordCoordinates Γ l)
    ((finiteVolumeBBFSiteWordCoordinates Γ l).symm (out ∘ Fin.cast hl))) = W k out
  rw [Equiv.apply_symm_apply]
  have hcast {j k : ℕ} (h : j = k) (v : Fin k → JetLeg × Q[Γ]) :
      W j (v ∘ Fin.cast h) = W k v := by
    subst k
    rfl
  exact hcast hl out

end TiltedIsing.Impl.Transfer
