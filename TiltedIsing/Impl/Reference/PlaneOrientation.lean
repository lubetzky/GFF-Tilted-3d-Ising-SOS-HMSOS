-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCovarianceEntry
public import TiltedIsing.Impl.Reference.PlaneWickReadout
public import TiltedIsing.Impl.Reference.PlaneWickTerm
public import TiltedIsing.Impl.Reference.PlaneRoutedTerm
public import TiltedIsing.Impl.RG.JetKernelTreeOccurrenceReindex
import TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
import Mathlib.Tactic

/-! # Exchanging the roles of black and white occurrences

Step (b4) of the plane readout, piece 4.  Under the project dictionary between plane colours and
jet labels (`referenceTorus_jetToLabel`), a plane occurrence of colour `true` (role `fastBlack` in
`referenceUV_torusPlacedRole`) carries a white jet label (odd).  The lattice occurrence family of a
plane retained subset is therefore the family `exchangedFamily` with the black and white blocks
exchanged.  We prove that the exchange transposes the plane covariance up to sign (the shell
multiplier is odd) and that the signed connected Wick sum is unchanged: the sign `(-1)^q` of the
exchange of the blocks of `q` slots cancels against the `q` signs of the covariance entries. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

theorem sign_sumComm_self (n : ℕ) :
    Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) = (-1) ^ n := by
  have h : Equiv.sumComm (Fin n) (Fin n) =
      (Equiv.boolProdEquivSum (Fin n)).permCongr
        (Equiv.prodCongrLeft (fun _ => Equiv.boolNot)) := by
    ext x
    rcases x with a | a <;> simp [Equiv.permCongr_apply, Equiv.boolProdEquivSum, Equiv.prodCongrLeft]
  rw [h, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft]
  have hb : Equiv.Perm.sign Equiv.boolNot = -1 := by
    have : Equiv.boolNot = Equiv.swap true false := by
      ext b; cases b <;> simp
    rw [this, Equiv.Perm.sign_swap (by decide)]
  simp [hb]

/-- The exchange of the black and white blocks of the slot enumeration. -/
@[expose] def blockExchange (q t : ℕ) : Equiv.Perm (Fin q ⊕ (Fin q ⊕ Fin t)) :=
  (Equiv.sumAssoc (Fin q) (Fin q) (Fin t)).permCongr
    (Equiv.sumCongr (Equiv.sumComm (Fin q) (Fin q)) (Equiv.refl (Fin t)))

theorem sign_blockExchange (q t : ℕ) :
    Equiv.Perm.sign (blockExchange q t) = (-1) ^ q := by
  unfold blockExchange
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, sign_sumComm_self]
  simp

@[simp] theorem blockExchange_inl (q t : ℕ) (i : Fin q) :
    blockExchange q t (.inl i) = .inr (.inl i) := by
  simp [blockExchange, Equiv.permCongr_apply]

@[simp] theorem blockExchange_inr_inl (q t : ℕ) (i : Fin q) :
    blockExchange q t (.inr (.inl i)) = .inl i := by
  simp [blockExchange, Equiv.permCongr_apply]

@[simp] theorem blockExchange_inr_inr (q t : ℕ) (a : Fin t) :
    blockExchange q t (.inr (.inr a)) = .inr (.inr a) := by
  simp [blockExchange, Equiv.permCongr_apply]

/-- The three-block enumeration of the occurrence slots. -/
@[expose] def slotEnum (q t : ℕ) : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Fin (q + q + t) :=
  ((Equiv.sumAssoc (Fin q) (Fin q) (Fin t)).symm.trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin t)))).trans finSumFinEquiv

@[simp] theorem slotEnum_inl (q t : ℕ) (i : Fin q) :
    slotEnum q t (.inl i) = Fin.castAdd t (Fin.castAdd q i) := by
  simp [slotEnum]

@[simp] theorem slotEnum_inr_inl (q t : ℕ) (i : Fin q) :
    slotEnum q t (.inr (.inl i)) = Fin.castAdd t (Fin.natAdd q i) := by
  simp [slotEnum]

@[simp] theorem slotEnum_inr_inr (q t : ℕ) (a : Fin t) :
    slotEnum q t (.inr (.inr a)) = Fin.natAdd (q + q) a := by
  simp [slotEnum]

/-- The exchange of the black and white blocks of occurrence slots. -/
@[expose] def slotExchange (q t : ℕ) : Equiv.Perm (Fin (q + q + t)) :=
  (slotEnum q t).permCongr (blockExchange q t)

theorem sign_slotExchange (q t : ℕ) :
    Equiv.Perm.sign (slotExchange q t) = (-1) ^ q := by
  unfold slotExchange
  rw [Equiv.Perm.sign_permCongr, sign_blockExchange]

theorem slotExchange_slotEnum (q t : ℕ) (x : Fin q ⊕ (Fin q ⊕ Fin t)) :
    slotExchange q t (slotEnum q t x) = slotEnum q t (blockExchange q t x) := by
  simp [slotExchange, Equiv.permCongr_apply]

theorem slotExchange_black (q t : ℕ) (i : Fin q) :
    slotExchange q t (Fin.castAdd t (Fin.castAdd q i)) = Fin.castAdd t (Fin.natAdd q i) := by
  have := slotExchange_slotEnum q t (.inl i)
  simpa using this

theorem slotExchange_white (q t : ℕ) (i : Fin q) :
    slotExchange q t (Fin.castAdd t (Fin.natAdd q i)) = Fin.castAdd t (Fin.castAdd q i) := by
  have := slotExchange_slotEnum q t (.inr (.inl i))
  simpa using this

theorem slotExchange_retained (q t : ℕ) (a : Fin t) :
    slotExchange q t (Fin.natAdd (q + q) a) = Fin.natAdd (q + q) a := by
  have := slotExchange_slotEnum q t (.inr (.inr a))
  simpa using this

variable {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}

/-- The occurrence family with the black and white blocks exchanged. -/
@[expose] noncomputable def exchangedFamily (A : GaussianOccurrenceFamily V (q + q + t)) :
    GaussianOccurrenceFamily V (q + q + t) :=
  firstTreeOccurrenceRelabel A (slotExchange q t)

theorem exchangedFamily_blackVertex (A : GaussianOccurrenceFamily V (q + q + t)) (i : Fin q) :
    (exchangedFamily A).blackVertex i = A.whiteVertex i := by
  unfold exchangedFamily GaussianOccurrenceFamily.blackVertex GaussianOccurrenceFamily.whiteVertex
  change A.owner (slotExchange q t (Fin.castAdd t (Fin.castAdd q i))) = _
  rw [slotExchange_black]

theorem exchangedFamily_whiteVertex (A : GaussianOccurrenceFamily V (q + q + t)) (i : Fin q) :
    (exchangedFamily A).whiteVertex i = A.blackVertex i := by
  unfold exchangedFamily GaussianOccurrenceFamily.blackVertex GaussianOccurrenceFamily.whiteVertex
  change A.owner (slotExchange q t (Fin.castAdd t (Fin.natAdd q i))) = _
  rw [slotExchange_white]

theorem exchangedFamily_owner_retained (A : GaussianOccurrenceFamily V (q + q + t)) (a : Fin t) :
    (exchangedFamily A).owner (Fin.natAdd (q + q) a) = A.owner (Fin.natAdd (q + q) a) := by
  unfold exchangedFamily
  change A.owner (slotExchange q t (Fin.natAdd (q + q) a)) = _
  rw [slotExchange_retained]

theorem exchangedFamily_wickSign {s : ℕ} (A : GaussianOccurrenceFamily (Fin s) (q + q + t)) :
    (exchangedFamily A).wickSign = (-1) ^ q * A.wickSign := by
  unfold exchangedFamily
  rw [jetKernelTree_wickSign_relabel, sign_slotExchange]
  simp

theorem shellInverseFourierInterpolation_const_mul (c : ℂ) (N : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation (fun q => c * N q) x = c * shellInverseFourierInterpolation N x := by
  unfold shellInverseFourierInterpolation
  simp only [mul_assoc]
  rw [integral_const_mul, Complex.real_smul, Complex.real_smul]
  ring

theorem planeLineMult_neg (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (w : Bool) (a b : ℕ)
    (q : ℝ × ℝ) :
    planeLineMult D g j w a b (-q) = (-1 : ℂ) ^ (a + b + 1) * planeLineMult D g j w a b q := by
  have hpow : infraredMomentumPower a b (-q) = (-1 : ℂ) ^ (a + b) * infraredMomentumPower a b q := by
    unfold infraredMomentumPower
    rw [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg, Complex.ofReal_neg, mul_neg, mul_neg,
      neg_pow, neg_pow, pow_add]
    ring
  unfold planeLineMult
  simp only [neg_neg]
  rw [hpow, (packet7C3Parameters D).shellMultiplier_neg, pow_succ]
  have hs : ((-1 : ℂ) ^ (a + b)) * ((-1 : ℂ) ^ (a + b)) = 1 := by
    rw [← mul_pow]; simp
  linear_combination (-(infraredMomentumPower a b q *
    (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
      (if w = true then 1 else -1) q)) * hs

theorem shellInverseFourierInterpolation_planeLineMult_neg (D : AdaptedInfraredCutoffData) (g : ℂ)
    (j : ℕ) (w : Bool) (a b : ℕ) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation (planeLineMult D g j w a b) (-x) =
      (-1 : ℂ) ^ (a + b + 1) * shellInverseFourierInterpolation (planeLineMult D g j w a b) x := by
  have h := shellInverseFourierInterpolation_comp_neg (planeLineMult D g j w a b) (-x)
  rw [neg_neg] at h
  rw [h]
  have : (fun q => planeLineMult D g j w a b (-q)) =
      fun q => (-1 : ℂ) ^ (a + b + 1) * planeLineMult D g j w a b q := funext (planeLineMult_neg D g j w a b)
  rw [this, shellInverseFourierInterpolation_const_mul]

/-- Exchanging the roles of black and white transposes the covariance up to sign. -/
theorem planeCovariance_exchange (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
    (d e : Fin q → List (Fin 2)) (i k : Fin q) :
    nativeSquarePlanarPlacementCovariance D g j ψ χ v u e d i k =
      -nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e k i := by
  by_cases h : ψ i = χ k
  · rw [nativeSquarePlanarPlacementCovariance_apply_of_eq D g j hz ψ χ v u e d i k h,
      nativeSquarePlanarPlacementCovariance_apply_of_eq D g j hz χ ψ u v d e k i h.symm]
    have hx : (packet7InitialRadius D / 2)⁻¹ • (u k - v i) =
        -((packet7InitialRadius D / 2)⁻¹ • (v i - u k)) := by
      rw [← smul_neg, neg_sub]
    rw [hx, ← h, shellInverseFourierInterpolation_planeLineMult_neg]
    have hab := list_count_fin_two (d k)
    have hab' := list_count_fin_two (e i)
    have h0 : (d k).count 0 + (e i).count 0 = (e i).count 0 + (d k).count 0 := add_comm _ _
    have h1 : (d k).count 1 + (e i).count 1 = (e i).count 1 + (d k).count 1 := add_comm _ _
    rw [h0, h1]
    unfold planeLineConst
    have hlen : (-1 : ℂ) ^ ((e i).count 0 + (d k).count 0 + ((e i).count 1 + (d k).count 1) + 1) =
        -((-1 : ℂ) ^ (e i).length * (-1 : ℂ) ^ (d k).length) := by
      rw [show (e i).count 0 + (d k).count 0 + ((e i).count 1 + (d k).count 1) + 1 =
        ((e i).count 0 + (e i).count 1) + ((d k).count 0 + (d k).count 1) + 1 by ring, hab, hab',
        pow_succ, pow_add]
      ring
    rw [hlen]
    have hsq : ((-1 : ℂ) ^ (d k).length) * ((-1 : ℂ) ^ (d k).length) = 1 := by
      rw [← mul_pow]; simp
    have hsq' : ((-1 : ℂ) ^ (e i).length) * ((-1 : ℂ) ^ (e i).length) = 1 := by
      rw [← mul_pow]; simp
    rw [add_comm (e i).length (d k).length]
    generalize ((((packet7InitialRadius D / 2 : ℝ) : ℂ)⁻¹) ^ ((d k).length + (e i).length)) = s1
    generalize (-((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) = s2
    generalize shellInverseFourierInterpolation
      (planeLineMult D g j (ψ i) ((e i).count 0 + (d k).count 0) ((e i).count 1 + (d k).count 1))
      ((packet7InitialRadius D / 2)⁻¹ • (v i - u k)) = S
    linear_combination (-(s2 * s1 * (-1 : ℂ) ^ (e i).length * S)) * hsq
  · have h' : ¬ χ k = ψ i := fun h2 => h h2.symm
    simp only [nativeSquarePlanarPlacementCovariance, Matrix.of_apply, h, h',
      neg_zero, ite_false]

end

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The slot enumeration with the black and white blocks exchanged. -/
@[expose] def exchangedPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) :
    Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i) :=
  (blockExchange q t).trans pick

@[simp] theorem exchangedPick_inl (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (i : Fin q) :
    exchangedPick pick (.inl i) = pick (.inr (.inl i)) := by
  simp [exchangedPick]

@[simp] theorem exchangedPick_inr_inl (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (i : Fin q) : exchangedPick pick (.inr (.inl i)) = pick (.inl i) := by
  simp [exchangedPick]

@[simp] theorem exchangedPick_inr_inr (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (a : Fin t) : exchangedPick pick (.inr (.inr a)) = pick (.inr (.inr a)) := by
  simp [exchangedPick]

theorem placedBlack_exchangedPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (P : PlacedBlocks f src) : placedBlack (exchangedPick pick) P = placedWhite pick P := by
  funext i; unfold placedBlack placedWhite; rw [exchangedPick_inl]

theorem placedWhite_exchangedPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (P : PlacedBlocks f src) : placedWhite (exchangedPick pick) P = placedBlack pick P := by
  funext i; unfold placedBlack placedWhite; rw [exchangedPick_inr_inl]

theorem placedRetained_exchangedPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (keepSource : Fin m → Σ i, Fin (src i)) (P : PlacedBlocks f src) :
    placedRetained (exchangedPick pick) keepSource P = placedRetained pick keepSource P := by
  funext k; cases k with
  | inl a => unfold placedRetained; simp only [Sum.elim_inl]; rw [exchangedPick_inr_inr]
  | inr l => rfl

theorem planeBlackDirs_exchangedPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) :
    planeBlackDirs (exchangedPick pick) dirs = planeWhiteDirs pick dirs := by
  funext i; unfold planeBlackDirs planeWhiteDirs; rw [exchangedPick_inl]

theorem planeWhiteDirs_exchangedPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) :
    planeWhiteDirs (exchangedPick pick) dirs = planeBlackDirs pick dirs := by
  funext i; unfold planeBlackDirs planeWhiteDirs; rw [exchangedPick_inr_inl]

theorem retainedVertex_exchangedPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (keepSource : Fin m → Σ i, Fin (src i)) :
    retainedVertex (exchangedPick pick) keepSource = retainedVertex pick keepSource := by
  funext k; cases k with
  | inl a => unfold retainedVertex; simp only [Sum.elim_inl]; rw [exchangedPick_inr_inr]
  | inr l => rfl

/-- The black and white compatibility of the exchanged slot enumeration. -/
theorem exchanged_compat (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i) :
    (∀ i, (exchangedPick pick (.inl i)).1 = (exchangedFamily A).blackVertex i) ∧
      ∀ i, (exchangedPick pick (.inr (.inl i))).1 = (exchangedFamily A).whiteVertex i := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [exchangedFamily_blackVertex, exchangedPick_inl, hw]
  · rw [exchangedFamily_whiteVertex, exchangedPick_inr_inl, hb]

theorem diracWickContractionGraph_exchanged (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (σ : Equiv.Perm (Fin q)) :
    diracWickContractionGraph (exchangedFamily A).blackVertex (exchangedFamily A).whiteVertex σ⁻¹ =
      diracWickContractionGraph A.blackVertex A.whiteVertex σ := by
  ext u v
  simp only [diracWickContractionGraph, exchangedFamily_blackVertex, exchangedFamily_whiteVertex]
  constructor
  · rintro ⟨hne, i, h | h⟩
    · refine ⟨hne, σ⁻¹ i, Or.inr ?_⟩
      simpa using h.symm
    · refine ⟨hne, σ⁻¹ i, Or.inl ?_⟩
      simpa using h.symm
  · rintro ⟨hne, i, h | h⟩
    · refine ⟨hne, σ i, Or.inr ?_⟩
      simpa using h.symm
    · refine ⟨hne, σ i, Or.inl ?_⟩
      simpa using h.symm

theorem gaussianMomentCoefficient_exchange {q : ℕ} (C C' : Matrix (Fin q) (Fin q) ℂ)
    (hC : ∀ i k, C' i k = -C k i) (σ : Equiv.Perm (Fin q)) :
    gaussianMomentCoefficient C' σ⁻¹ = (-1 : ℂ) ^ q * gaussianMomentCoefficient C σ := by
  unfold gaussianMomentCoefficient
  simp only [hC, Equiv.Perm.sign_inv, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have h : ∏ i, C i (σ⁻¹ i) = ∏ k, C (σ k) k := by
    rw [← Equiv.prod_comp σ (fun i => C i (σ⁻¹ i))]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp
  rw [h]
  ring

/-- The connected Wick sum of the exchanged family is `(-1)^q` times the original one. -/
theorem planeConnectedWickSum_exchange
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src) :
    planeConnectedWickSum D g j (exchangedFamily A) (exchangedPick pick) ψ χ dirs P =
      (-1 : ℂ) ^ q * planeConnectedWickSum D g j A pick χ ψ dirs P := by
  unfold planeConnectedWickSum
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin q)))]
  simp only [Equiv.inv_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [diracWickContractionGraph_exchanged]
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · simp only [hc, ite_true]
    have e1 : (fun i => dirs ((exchangedPick pick) (Sum.inl i)).fst
        ((exchangedPick pick) (Sum.inl i)).snd) = planeWhiteDirs pick dirs :=
      planeBlackDirs_exchangedPick pick dirs
    have e2 : (fun i => dirs ((exchangedPick pick) (Sum.inr (Sum.inl i))).fst
        ((exchangedPick pick) (Sum.inr (Sum.inl i))).snd) = planeBlackDirs pick dirs :=
      planeWhiteDirs_exchangedPick pick dirs
    rw [placedBlack_exchangedPick, placedWhite_exchangedPick, e1, e2]
    exact gaussianMomentCoefficient_exchange _ _
      (fun i k => planeCovariance_exchange D g j hz χ ψ _ _ _ _ i k) σ
  · simp [hc]

/-- The signed connected Wick sum is unchanged under the exchange of black and white. -/
theorem wickSign_mul_planeConnectedWickSum_exchange
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src) :
    (exchangedFamily A).wickSign * planeConnectedWickSum D g j (exchangedFamily A)
        (exchangedPick pick) ψ χ dirs P =
      A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs P := by
  rw [exchangedFamily_wickSign, planeConnectedWickSum_exchange D g j hz]
  have hsq : ((-1 : ℂ) ^ q) * ((-1 : ℂ) ^ q) = 1 := by rw [← mul_pow]; simp
  linear_combination (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs P) * hsq

end

end TiltedIsing.Impl.Reference.Packet7R1
