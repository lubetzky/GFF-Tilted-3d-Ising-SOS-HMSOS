-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorRetainedMass
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # Taylor derivative rows in the retained site-word carrier -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Ordered site-word index of a bilinear with one derivative. -/
@[expose] noncomputable def witnessEndpointSampledDerivativeWordIndex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ} (hn : 0 < n)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) (i a : Fin 2) (p : Fin 2 → Q[Γ]) :
    FiniteVolumeBBFSiteWordIndex Γ n :=
  ⟨⟨0, by omega⟩, (finiteVolumeBBFSiteWordCoordinates Γ 0).symm
    (fun l => ((α l, Function.update (fun _ => JetMultiIndex.zero) i (JetMultiIndex.unit a) l),
      anchor + p l))⟩

/-- A single sampled Taylor derivative channel placed in the common
retained word carrier. Each word has two fermion slots and one derivative
in direction `a` on slot `i`. -/
@[expose] noncomputable def witnessEndpointSampledTaylorDerivativeWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ} (hn : 0 < n)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) (i a : Fin 2) (m : (Fin 2 → Q[Γ]) → ℂ)
    (j : FiniteVolumeBBFSiteWordIndex Γ n) : ℂ :=
  ∑ p, if witnessEndpointSampledDerivativeWordIndex Γ hn α anchor i a p = j then m p else 0

private theorem sampledDerivativeOrder_sum (i a : Fin 2) :
    ∑ l : Fin 2, (Function.update (fun _ => JetMultiIndex.zero) i (JetMultiIndex.unit a) l).order = 1 := by
  have hzero : JetMultiIndex.zero.order = 0 := by simp [JetMultiIndex.order, JetMultiIndex.zero]
  have hunit : (JetMultiIndex.unit a).order = 1 := by
    simp [JetMultiIndex.order, JetMultiIndex.unit]
  have hupdate (l : Fin 2) :
      (Function.update (fun _ => JetMultiIndex.zero) i (JetMultiIndex.unit a) l).order =
        if l = i then 1 else 0 := by
    by_cases h : l = i
    · subst l
      simp [hunit]
    · simp [h, hzero]
  simp [hupdate]

private theorem sampledDerivativeWord_weight
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ} (hn : 0 < n)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) (i a : Fin 2) (p : Fin 2 → Q[Γ])
    (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    let j := witnessEndpointSampledDerivativeWordIndex Γ hn α anchor i a p
    witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (j.1.val + 2)
      (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2) =
      ρ ^ 2 * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 p) := by
  intro j
  let ν := Function.update (fun _ => JetMultiIndex.zero) i (JetMultiIndex.unit a)
  have hrow : finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2 =
      fun l : Fin 2 => ((α l, ν l), anchor + p l) :=
    (finiteVolumeBBFSiteWordCoordinates Γ 0).apply_symm_apply _
  have hx : (Fin.cons anchor (fun l => anchor + p l) : Fin 3 → Q[Γ]) =
      fun l => (Fin.cons 0 p : Fin 3 → Q[Γ]) l + anchor := by
    funext l
    exact Fin.cases (by simp) (fun j => by simp [add_comm]) l
  change witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor 2
    (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2) = _
  rw [hrow]
  unfold witnessEndpointSampledRetainedAnchorWeight
  rw [hx, finiteVolumeJetBBFPositionWeight_translate, norm_mul, norm_pow,
    Complex.norm_of_nonneg (mul_nonneg hρ (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt hs.le,
    norm_prod]
  simp only [norm_pow, Complex.norm_of_nonneg hs.le]
  rw [Finset.prod_pow_eq_pow_sum, show (∑ l : Fin 2, (ν l).order) = 1 from
    sampledDerivativeOrder_sum i a, pow_one]
  field_simp

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Placing one sampled derivative channel in the
ordered word carrier preserves its exterior readout and gives its
anchored norm with the outgoing engineering units. A balanced input
flavour tuple gives balanced output words, each with one derivative. -/
theorem witnessEndpoint_sampledTaylorDerivativeWords_readout_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n d : ℕ} (hn : 0 < n)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) (i a : Fin 2) (m : (Fin 2 → Q[Γ]) → ℂ)
    (v : JetLeg × Q[Γ] → GeneratorSpace d) (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    let I := FiniteVolumeBBFSiteWordIndex Γ n
    let b := witnessEndpointSampledTaylorDerivativeWords Γ hn α anchor i a m
    let W (j : I) := witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor
      (j.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2)
    let ν := Function.update (fun _ => JetMultiIndex.zero) i (JetMultiIndex.unit a)
    ((∑ j, b j • ((finiteVolumeBBFSiteWord j).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod) =
      ∑ p, m p • ExteriorAlgebra.ιMulti ℂ 2 (fun l => v ((α l, ν l), anchor + p l))) ∧
    (∑ j, W j * ‖b j‖) ≤ ρ ^ 2 * ∑ p, finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 p) * ‖m p‖ ∧
    (∀ j, b j ≠ 0 → j.1.val = 0 ∧
      (∑ l, ((finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2 l).1.2).order) = 1 ∧
      (InfraredBalancedLabels α → InfraredBalancedLabels j.2.1)) := by
  intro I b W ν
  let J := witnessEndpointSampledDerivativeWordIndex Γ hn α anchor i a
  let node (j : I) :=
    ((finiteVolumeBBFSiteWord j).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod
  have hrow (p : Fin 2 → Q[Γ]) : finiteVolumeBBFSiteWordCoordinates Γ (J p).1 (J p).2 =
      fun l : Fin 2 => ((α l, ν l), anchor + p l) :=
    (finiteVolumeBBFSiteWordCoordinates Γ 0).apply_symm_apply _
  have hsum (p : Fin 2 → Q[Γ]) (M : Type) [AddCommMonoid M] (F : I → M) :
      (∑ j : I, if J p = j then F j else 0) = F (J p) := by
    rw [Finset.sum_eq_single (J p)]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      exact ite_eq_right hj.symm
    · simp
  refine ⟨?_, ?_, ?_⟩
  · change (∑ j, (∑ p, if J p = j then m p else 0) • node j) = _
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    have heval : (∑ j : I, (if J p = j then m p else 0) • node j) =
        ∑ j : I, if J p = j then m p • node j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [heval, hsum p _ (fun j => m p • node j)]
    have hnode : node (J p) = ExteriorAlgebra.ιMulti ℂ 2 (fun l => v ((α l, ν l), anchor + p l)) := by
      have he : Even ((J p).1.val + 2) := by change Even 2; decide
      unfold node finiteVolumeBBFSiteWord
      rw [ite_eq_left he]
      simp only [List.map_ofFn, ExteriorAlgebra.ιMulti_apply]
      change (List.ofFn ((fun l => ExteriorAlgebra.ι ℂ (v l)) ∘
        finiteVolumeBBFSiteWordCoordinates Γ (J p).1 (J p).2)).prod = _

      rw [hrow]
      rfl
    rw [hnode]
  · have hW (j : I) : 0 ≤ W j := by
      unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
      positivity
    calc
      _ ≤ ∑ j, ∑ p, if J p = j then W j * ‖m p‖ else 0 := by
        apply Finset.sum_le_sum
        intro j _
        change W j * ‖∑ p, if J p = j then m p else 0‖ ≤ _
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hW j)).trans_eq ?_
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> simp
      _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [hsum p ℝ (fun j => W j * ‖m p‖)]
        rw [show W (J p) = _ from sampledDerivativeWord_weight Γ hn α anchor i a p κ ρ s hρ hs]
        ring
  · intro j hj
    have hex : ∃ p, J p = j := by
      by_contra h
      push Not at h
      exact hj (Finset.sum_eq_zero fun p _ => ite_eq_right (h p))
    obtain ⟨p, rfl⟩ := hex
    refine ⟨rfl, ?_, ?_⟩
    · rw [hrow]
      exact sampledDerivativeOrder_sum i a
    · have hlabel : (J p).2.1 = α := by
        funext l
        exact congrArg (fun z : JetLeg × Q[Γ] => z.1.1) (congrFun (hrow p) l)
      rw [hlabel]
      exact id

end TiltedIsing.Impl.Transfer
