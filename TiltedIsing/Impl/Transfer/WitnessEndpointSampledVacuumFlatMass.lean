-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumPhysicalWords
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBalancedOrder
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Degree and colour fibres of the sampled marked vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Degree and local colour mask of one complete site word. -/
abbrev WitnessEndpointSampledWordColour (d : ℕ) :=
  Σ k : Fin (2 * d), Fin (k.val + 2) → Bool

/-- The degree and colour of a site word depend only on its labels,
so they are unaffected by the position of its origin. -/
@[expose] noncomputable def witnessEndpointSampledWordColour
    {Γ : AddSubgroup (ℤ × ℤ)} {d : ℕ} (u : FiniteVolumeBBFSiteWordIndex Γ d) :
    WitnessEndpointSampledWordColour d :=
  ⟨u.1, fun j => decide ((finiteVolumeBBFSiteWordCoordinates Γ _ u.2 j).1.1.val % 2 = 0)⟩

/-- The dependent equality on a word of specified degree and colour
is equivalent to the pointwise colour test in the prescribed degree. -/
theorem witnessEndpoint_sampledWordColour_eq_iff
    {Γ : AddSubgroup (ℤ × ℤ)} {d : ℕ} (u : FiniteVolumeBBFSiteWordIndex Γ d)
    (f : Fin (2 * d)) (b : Fin (f.val + 2) → Bool) :
    witnessEndpointSampledWordColour u = ⟨f, b⟩ ↔
      ∃ h : u.1 = f, ∀ j, decide ((finiteVolumeBBFSiteWordCoordinates Γ _ u.2
        (Fin.cast (congrArg (fun k : Fin (2 * d) => k.val + 2) h.symm) j)).1.1.val % 2 = 0) =
        b j := by
  rcases u with ⟨k, x⟩
  constructor
  · intro h
    have hk : k = f := congrArg Sigma.fst h
    subst k
    refine ⟨rfl, ?_⟩
    exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  · rintro ⟨h, hb⟩
    change k = f at h
    subst k
    exact congrArg (Sigma.mk f) (funext hb)

/-- Reindex site-word coefficients at fixed degrees by their absolute
jet and position assignments. The filter fixes the ordered colour mask
in each vertex (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledSiteWordColour_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d : ℕ}
    (f : Fin (r + 1) → Fin (2 * d))
    (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    {M : Type*} [AddCommMonoid M]
    (F : (Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d) → M) :
    let read (u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d) i :=
      fun j => decide ((finiteVolumeBBFSiteWordCoordinates Γ _ (u i).2 j).1.1.val % 2 = 0)
    (∑ u ∈ Finset.univ.filter (fun u => ∀ i, ∃ h : (u i).1 = f i,
      ∀ j, read u i (Fin.cast (congrArg (fun k : Fin (2 * d) => k.val + 2) h.symm) j) = b i j), F u) =
      ∑ y ∈ Finset.univ.filter
        (fun y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] =>
          ∀ i j, decide ((y i j).1.1.val % 2 = 0) = b i j),
        F (fun i => ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩) := by
  intro read
  let Y := (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]
  let pack (y : Y) (i : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ d :=
    ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
  have hp (y : Y) (i : Fin (r + 1)) :
      finiteVolumeBBFSiteWordCoordinates Γ _ (pack y i).2 = y i :=
    Equiv.apply_symm_apply _ _
  have hi : Function.Injective pack := by
    intro y z h
    funext i
    have h' : (pack y i).2 = (pack z i).2 :=
      eq_of_heq (Sigma.mk.inj_iff.mp (congrFun h i)).2
    rw [← hp y i, ← hp z i, h']
  classical
  rw [← Finset.sum_image (fun a _ c _ h => hi h)]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hu
    let y : Y := fun i j => finiteVolumeBBFSiteWordCoordinates Γ _ (u i).2
      (Fin.cast (congrArg (fun k : Fin (2 * d) => k.val + 2) (Classical.choose (hu i)).symm) j)
    have hy : ∀ i j, decide ((y i j).1.1.val % 2 = 0) = b i j :=
      fun i => Classical.choose_spec (hu i)
    refine ⟨y, hy, funext fun i => ?_⟩
    have hpack (v : FiniteVolumeBBFSiteWordIndex Γ d) (h : v.1 = f i) :
        (⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (fun j =>
          finiteVolumeBBFSiteWordCoordinates Γ _ v.2
            (Fin.cast (congrArg (fun k : Fin (2 * d) => k.val + 2) h.symm) j))⟩ :
          FiniteVolumeBBFSiteWordIndex Γ d) = v := by
      rcases v with ⟨k, x⟩
      change k = f i at h
      subst k
      simp
    exact hpack (u i) (Classical.choose (hu i))
  · rintro ⟨y, hy, rfl⟩ i
    refine ⟨rfl, fun j => ?_⟩
    change decide ((finiteVolumeBBFSiteWordCoordinates Γ _ (pack y i).2 j).1.1.val % 2 = 0) = b i j
    rw [hp]
    exact hy i j

set_option backward.isDefEq.respectTransparency false in
/-- At fixed even degrees and a balanced colour mask, flatten the
complete site words in the order used by the sampled covariance.
Their absolute mass is bounded by the compatible flat assignments.
All row coefficients, including the marked one, are evaluated at the
original ordered slots (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledVacuumColour_flat_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    {r : ℕ} (f : Fin (r + 1) → ℕ)
    (b : (i : Fin (r + 1)) → Fin (f i + 2) → Bool)
    (U : (i : Fin (r + 1)) → (Fin (f i + 2) → JetLeg × Q[Γ]) → ℂ) :
    let slot := (jetKernelOneStepInputEnum (fun i => f i + 2)).symm
    let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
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
    (∑ y ∈ Finset.univ.filter (fun y : Y =>
      ∀ i j, decide ((y i j).1.1.val % 2 = 0) = b i j),
      ‖((r + 1).factorial : ℂ)⁻¹ * ((∏ i, U i (y i)) *
        renormalizedVertexCumulant a (C (coord y)))‖) ≤
    ∑ y ∈ Finset.univ.filter good,
      ‖((r + 1).factorial : ℂ)⁻¹ *
        (jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a (C y))‖ := by
  intro slot role n q hb σ a hlen K good C Y coord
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
      simpa [role, firstTreeChoiceRole, coord, ← hy] using h
    · intro i
      have h := firstTreeBalancedRoleEnum_white role hb i
      change role (σ (Fin.castAdd n (Fin.natAdd q i))) = .fastWhite at h
      have h' : ¬ (coord y (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 0 := by
        simpa [role, firstTreeChoiceRole, coord, ← hy] using h
      change (coord y (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 1
      omega
  let M (z : Fin (q + q + n) → JetLeg × Q[Γ]) :=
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
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => norm_nonneg _)
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood y (Finset.mem_filter.mp hy).2⟩

/-- Apply the physical Gram estimate to an occurrence family whose
external count is zero, keeping the selected role enumeration intact. -/
theorem witnessEndpoint_sampledVacuumColourWordMass_le_of_noExternal
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hcGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    {r q n : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (anchor : Q[Γ])
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let Ku := fun i => witnessEndpointRescaledVacuumRow s ρ (K i)
    let W (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
    (∀ i, i ≠ root →
      (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        W i y.val * ‖Ku i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) →
    ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (y j).2))) *
          ‖Ku root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root) →
    let good (y : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      (∀ i : Fin q, (y (Fin.castAdd n (Fin.castAdd q i))).1.1.val % 2 = 0) ∧
      (∀ i : Fin q, (y (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 1)
    let C (y : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      jetKernelOneStepCovariance (fun l m => finiteVolumeBBFGridPairing Γ τ g
        (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)) (fun i => y (Fin.castAdd n i))
    (∑ y ∈ Finset.univ.filter good,
      ‖((r + 1).factorial : ℂ)⁻¹ *
        (jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a (C y))‖) ≤
      (s ^ 2 * (Λ / 2) ^ r / (r + 1)) * ∏ i, N i := by
  subst n
  exact witnessEndpoint_sampledVacuumColourWordMass_le Γ τ g κ ρ s cGram Λ
    hκ hρ hs hcGram hΛ hreserve a heven root pivot anchor K hK N A B

end TiltedIsing.Impl.Transfer
