-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedTree
import Mathlib.Tactic

/-! # Signed shell comparison with source labels held fixed on the lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped BigOperators

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem summable_pinnedPlanar
    {A B : Type*} (P L I : A → B → ℂ) (mass : A → ℝ) (T : ℝ)
    (hmass : Summable mass) (hmass0 : ∀ y, 0 ≤ mass y)
    (hP : ∀ y η, ‖P y η‖ ≤ mass y) (hI : ∀ y η, ‖I y η‖ ≤ 1)
    (hL : ∀ y, Summable (fun η => ‖L y η‖) ∧ (∑' η, ‖L y η‖) ≤ T) :
    Summable (fun v : A × B => ‖P v.1 v.2 * (L v.1 v.2 * I v.1 v.2)‖) := by
  have hs : Summable (fun v : A × B => mass v.1 * ‖L v.1 v.2‖) := by
    apply (summable_prod_of_nonneg (fun v => mul_nonneg (hmass0 v.1) (norm_nonneg _))).2
    refine ⟨fun y => ((hL y).1).mul_left (mass y), ?_⟩
    simp_rw [tsum_mul_left]
    exact (hmass.mul_right T).of_nonneg_of_le
      (fun y => mul_nonneg (hmass0 y) (tsum_nonneg fun _ => norm_nonneg _))
      (fun y => mul_le_mul_of_nonneg_left (hL y).2 (hmass0 y))
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨y, η⟩ => ?_
  simp only [norm_mul]
  exact mul_le_mul (hP y η) (mul_le_of_le_one_right (norm_nonneg _) (hI y η))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hmass0 y)

private theorem pinnedHistory_sub_add_endpoint
    {A B : Type*} {x g : ℂ} (Q P : A → B → ℂ)
    (hQ : Summable (fun v : A × B => ‖Q v.1 v.2‖))
    (hP : Summable (fun v : A × B => ‖P v.1 v.2‖))
    (h : x - (∑' y, ∑' η, Q y η) = g) :
    Summable (fun v : A × B => ‖Q v.1 v.2 - P v.1 v.2‖) ∧
    x - (∑' y, ∑' η, P y η) = g + (∑' y, ∑' η, (Q y η - P y η)) := by
  refine ⟨(hQ.add hP).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _), ?_⟩
  have hs (y : A) : (∑' η, (Q y η - P y η)) = (∑' η, Q y η) - (∑' η, P y η) :=
    ((hQ.prod_factor y).of_norm).tsum_sub ((hP.prod_factor y).of_norm)
  simp only [hs, hQ.of_norm.prod.tsum_sub hP.of_norm.prod]
  rw [← h]
  abel

/-- An absolute-position source kernel supplies a common envelope for
its values at each period lift. The relative configurations may already
be restricted to one quotient fibre. Summing the translation once to
construct the envelope costs at most the full absolute-position mass
of the pinned kernel (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_liftEnvelope_of_absolutePositions
    {J X Y : Type*} [AddCommGroup X] (pivot : J)
    (relative : Y → J → X) (hinj : Function.Injective relative)
    (hpivot : ∀ y, relative y pivot = 0)
    (K : (J → X) → ℂ) (hK : Summable fun x => ‖K x‖) :
    let row (y : Y) (shift : X) := ‖K (fun j => relative y j + shift)‖
    let M (y : Y) := ∑' shift, row y shift
    Summable M ∧ (∑' y, M y) ≤ ∑' x, ‖K x‖ ∧ ∀ y shift, row y shift ≤ M y := by
  intro row M
  let lift (v : Y × X) (j : J) := relative v.1 j + v.2
  have hlift : Function.Injective lift := by
    intro v w h
    have hshift : v.2 = w.2 := by
      simpa only [lift, hpivot, zero_add] using congrFun h pivot
    refine Prod.ext (hinj (funext fun j => ?_)) hshift
    exact add_right_cancel (by simpa only [lift, hshift] using congrFun h j)
  have hrow : Summable (fun v : Y × X => row v.1 v.2) := hK.comp_injective hlift
  refine ⟨hrow.prod, ?_, fun y x => (hrow.prod_factor y).le_tsum x (fun _ _ => norm_nonneg _)⟩
  rw [← hrow.tsum_prod]
  exact tsum_comp_le_tsum_of_inj hK (fun _ => norm_nonneg _) hlift

set_option backward.isDefEq.respectTransparency false in
/-- For one selected signed BBF history, separate the residual covariance
defect from the incoming endpoint defect. The actual planar endpoint
coefficients may depend on the absolute lifted positions of the children.
The pin and the selected contraction order are shared, and the common
coefficient carries the original connected-expansion normalization.
This is the lift identity used before estimating the two types of marks
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_pinnedHistory_sub_eq_of_endpointRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (root : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Q[Γ])
    {Y : Fin (r + 1) → Type*} (Z : ((i : Fin (r + 1)) → Y i) →
      Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (hZ : ∀ y i, ((Z y i).1, ((Z y i).2 : Q[Γ])) = z i)
    (K : (i : Fin (r + 1)) → Y i → ℂ) (U : Fin (r + 1) → ℂ)
    (hK : ∀ i, Summable (fun y => ‖K i y‖)) (hU : ∀ i, HasSum (K i) (U i))
    (P : (i : Fin (r + 1)) → Y i → {η : Fin (r + 1) → Γ // η root = 0} → ℂ)
    (M : (i : Fin (r + 1)) → Y i → ℝ) (hM : ∀ i, Summable (M i))
    (hP : ∀ i y η, ‖P i y η‖ ≤ M i y)
    (coeff : ℂ) :
    let s := infraredScale D.shell k
    let F := fun l m : JetLeg => fun x : ℤ × ℤ => τ (infraredLabelFlavor l.1) x *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun i => z (Fin.castAdd n i))
    let lifted := fun y (η : {η : Fin (r + 1) → Γ // η root = 0}) j =>
      ((Z y j).1, (Z y j).2 + (η.val (a.owner j)).val)
    let C := fun y η => jetKernelOneStepCovariance (fun l m => F l.1 m.1 (l.2 - m.2))
      (fun i => lifted y η (Fin.castAdd n i))
    let I (A : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex A t h.2.val).det
    let L := fun y η => contractionCovarianceProduct (C y η) h.2.val
    let baseline := fun y => coeff * ∏ i, K i (y i)
    let planar := fun y η => coeff * ∏ i, P i (y i) η
    let planarTerm := fun y η => planar y η * (L y η * I (C y η))
    let gramDefect := fun y η => baseline y * (L y η * (I J - I (C y η)))
    let endpointDefect := fun y η => (baseline y - planar y η) * (L y η * I (C y η))
    let A := (i : Fin (r + 1)) → Y i
    let B := {η : Fin (r + 1) → Γ // η root = 0}
    Summable (fun v : A × B => ‖planarTerm v.1 v.2‖) ∧
    Summable (fun v : A × B => ‖gramDefect v.1 v.2‖) ∧
    Summable (fun v : A × B => ‖endpointDefect v.1 v.2‖) ∧
    coeff * ((∏ i, U i) * (contractionCovarianceProduct J h.2.val * I J)) -
      (∑' y, ∑' η, planarTerm y η) =
      (∑' y, ∑' η, gramDefect y η) + (∑' y, ∑' η, endpointDefect y η) := by
  classical
  intro s F J lifted C I L baseline planar planarTerm gramDefect endpointDefect A B
  let ordinary (y : A) (η : B) := baseline y * (L y η * I (C y η))
  obtain ⟨hOrdinary, hGram, hDiff⟩ :=
    sourceRGShellBounds_selectedTree_sub_eq_endpointLiftSum Γ τ hτ D k κ c₁ cΓ cGram
      g hm hg hcost a h root z Z hZ K U hK hU coeff
  let mass (y : A) := ‖coeff‖ * ∏ i, M i (y i)
  have hnonneg (i : Fin (r + 1)) (y : Y i) : 0 ≤ M i y :=
    (norm_nonneg _).trans (hP i y ⟨0, rfl⟩)
  have hmass0 (y : A) : 0 ≤ mass y := by
    exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => hnonneg i (y i))
  have hmass : Summable mass :=
    ((jetKernelOneStep_fintype_product_rows M (fun i => ∑' y, M i y)
      hnonneg hM (fun _ => le_rfl)).1).mul_left _
  have hPlanarMajor (y : A) (η : B) : ‖planar y η‖ ≤ mass y := by
    simp only [planar, mass, norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hP i _ η))
      (norm_nonneg _)
  obtain ⟨H, hHNorm, hHInner, left, right, hPair, hLeft, hRight⟩ :=
    sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
  letI := hHNorm
  letI := hHInner
  have hResidual (y : A) (η : B) : ‖I (C y η)‖ ≤ 1 := by
    let b (i : Fin q) := lifted y η (Fin.castAdd n (Fin.castAdd q i))
    let w (j : Fin q) := lifted y η (Fin.castAdd n (Fin.natAdd q j))
    have hInner : C y η = fun i j => inner ℂ (left (b i)) (right (w j)) := by
      ext i j
      rw [← hPair]
      simp only [C, F, b, w, jetKernelOneStepCovariance, jetKernelOneStepUnitPairing,
        jetKernelOneStepJetPairing, sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, sub_zero, s]
    rw [hInner]
    exact wickResidualIntegral_unit_le h.1.val a.blackVertex a.whiteVertex h.2.val
      (left ∘ b) (right ∘ w) (fun i => hLeft (b i)) (fun j => hRight (w j))
  have hLabel (y : A) (i) : (Z y i).1 = (z i).1 := congrArg Prod.fst (hZ y i)
  let lineMass := ∏ i : Fin h.1.val.toList.length,
    let l := z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i)))
    let m := z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)))
    ∑' x, ‖F l.1 m.1 x‖
  have hLine (y : A) : Summable (fun η => ‖L y η‖) ∧
      (∑' η, ‖L y η‖) ≤ lineMass := by
    have hh := sourceRGShellBounds_selectedTree_hasSum Γ τ hτ D k κ c₁ cΓ cGram
      g hm hg a h root (Z y)
    dsimp only at hh
    simp only [hLabel] at hh
    simpa only [L, C, lifted, F, s, lineMass, hLabel] using And.intro hh.1 hh.2.2
  have hPlanar : Summable (fun v : A × B => ‖planarTerm v.1 v.2‖) :=
    summable_pinnedPlanar planar L (fun y η => I (C y η)) mass lineMass
      hmass hmass0 hPlanarMajor hResidual hLine
  have hEndpointEq (y : A) (η : B) : endpointDefect y η = ordinary y η - planarTerm y η := by
    simp only [endpointDefect, ordinary, planarTerm, sub_mul]
  obtain ⟨hs, heq⟩ := pinnedHistory_sub_add_endpoint ordinary planarTerm hOrdinary hPlanar hDiff
  exact ⟨hPlanar, hGram, by simpa only [hEndpointEq] using hs,
    by simpa only [hEndpointEq] using heq⟩

end TiltedIsing.Impl.Transfer

end
