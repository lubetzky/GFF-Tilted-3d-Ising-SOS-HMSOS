-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedGMT20Shell
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedGMT20Coupling
import Mathlib.Tactic

/-! # Coupling order in the connected finite-shell expansion

The connected logarithm retains the physical coupling to the power of its
order after any finite sequence of Gaussian integrations. This is a finite
carrier identity; the continuum selected-measure identification is separate.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann TiltedIsing.Impl.Reference

private theorem product_smul {ι : Type*} (l : List ι) (a : ι → ℂ)
    {n : ℕ} (F : ι → Algebra n) :
    (l.map fun i => a i • F i).prod = (l.map a).prod • (l.map F).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- Successive Gaussian integrations preserve the coupling degree of each moment. -/
theorem referencePlanar_successiveMoment_smul {n : ℕ}
    (Cs : List (Matrix (Fin n) (Fin n) ℂ)) (V : Algebra n) (c : ℂ) (k : ℕ) :
    diracSuccessiveMoment Cs (c • V) k = c^k • diracSuccessiveMoment Cs V k := by
  induction Cs with
  | nil => simp [diracSuccessiveMoment, smul_pow]
  | cons C Cs ih => simp only [diracSuccessiveMoment, ih, map_smul]

/-- The connected logarithm is homogeneous in the input interaction at each
order, including the vacuum normalization terms. -/
theorem referencePlanar_successiveConnected_smul {n : ℕ}
    (Cs : List (Matrix (Fin n) (Fin n) ℂ)) (V : Algebra n) (c : ℂ) (order : ℕ) :
    diracSuccessiveConnectedCoefficient Cs (c • V) order =
      c^order • diracSuccessiveConnectedCoefficient Cs V order := by
  have hm {r : ℕ} (a : Fin order → Fin r) :
      (List.ofFn fun j : Fin r => diracSuccessiveMoment Cs (c • V)
        (Finset.univ.filter fun i => a i = j).card).prod =
      c^order • (List.ofFn fun j : Fin r => diracSuccessiveMoment Cs V
        (Finset.univ.filter fun i => a i = j).card).prod := by
    simp only [referencePlanar_successiveMoment_smul]
    rw [show (List.ofFn fun j : Fin r => c ^ (Finset.univ.filter fun i => a i = j).card •
        diracSuccessiveMoment Cs V (Finset.univ.filter fun i => a i = j).card) =
        (List.ofFn (fun j : Fin r => j)).map (fun j =>
          c ^ (Finset.univ.filter fun i => a i = j).card •
          diracSuccessiveMoment Cs V (Finset.univ.filter fun i => a i = j).card) by simp [Function.comp_def]]
    rw [product_smul]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
    rw [Finset.prod_pow_eq_pow_sum]
    have hc : (∑ j : Fin r, (Finset.univ.filter fun i => a i = j).card) = order := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := a)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    rw [hc]
  simp only [diracSuccessiveConnectedCoefficient, diracLogMomentCoefficient, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [hm]
    simp only [smul_smul]
    congr 1
    ring
  · simp

/-- The actual GMT20 interaction has the corresponding coupling power after
any finite sequence of Gaussian integrations and connected normalization. -/
theorem referencePlanar_gmt20_successiveConnected_coupling
    (P : GMT20Parameters) (L : ℝ) (N : ℤ) (lam : ℝ)
    (Cs : List (Matrix (Fin (P.dim L N)) (Fin (P.dim L N)) ℂ)) (order : ℕ) :
    diracSuccessiveConnectedCoefficient Cs (P.scaledInteraction L N lam) order =
      (lam : ℂ)^order • diracSuccessiveConnectedCoefficient Cs
        (P.scaledInteraction L N 1) order := by
  unfold GMT20Parameters.scaledInteraction
  rw [gmt20_interactionOf_coupling, referencePlanar_successiveConnected_smul]

/-- The adapted connected shell transport with the physical coupling
extracted at each order. This combines the finite-shell transport and the
homogeneity of the connected logarithm. -/
theorem referencePlanar_gmt20_integerShell_connected_coupling
    (P : GMT20Parameters) (hP : P.HasHoneycombProfile) (lam : ℝ)
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (q : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) → ℝ × ℝ)
    (chirality : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) → Bool)
    (js : List ℤ) (k : ℕ) :
    let b := fun i => ((infraredScale D.shell 0 : ℂ) *
      (if chirality i then Complex.I else -Complex.I))⁻¹
    let C : ℤ → Matrix _ _ ℂ := fun j => Matrix.of fun i l =>
      if i = l then referenceDensityShellProfilePropagator j (chirality i)
        (D.A ((infraredScale D.shell 0)⁻¹ • q i)) else 0
    let Cadapt : ℤ → Matrix _ _ ℂ := fun j => Matrix.of fun i l =>
      if i = l then (referencePlanar_adaptedIntegerShellCutoff D j (q i) : ℂ) /
        linearDispersion D.shell (if chirality i then 0 else 1) (q i) else 0
    diracSuccessiveConnectedCoefficient (js.map C)
      (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
        (fun i l => if i = l then b i else 0)
        (fun i l => if i = l then 1 else 0))
        (GMT20Parameters.carrierMap hP hL N (P.scaledInteraction L (N : ℤ) lam))) k =
    (lam : ℂ)^k • ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
      (fun i l => if i = l then b i else 0)
      (fun i l => if i = l then 1 else 0))
      (diracSuccessiveConnectedCoefficient (js.map Cadapt)
        (gmt20WardInteraction (P.toWard 1) L hL N) k) := by
  dsimp only
  have hscale : P.scaledInteraction L (N : ℤ) lam =
      (lam : ℂ) • P.scaledInteraction L (N : ℤ) 1 := by
    unfold GMT20Parameters.scaledInteraction
    exact gmt20_interactionOf_coupling P L N lam _
  rw [hscale, map_smul, map_smul, referencePlanar_successiveConnected_smul]
  rw [referencePlanar_gmt20_integerShell_connected P hP 1 L hL N D hχ q chirality js k]

/-- The mapped GMT20 vertex contributes both the physical coupling and
its field normalization at every connected order. -/
theorem referencePlanar_gmt20_ward_connected_normalization
    (P : GMT20Parameters) (lam : ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (Cs : List (Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) ℂ)) (k : ℕ) :
    diracSuccessiveConnectedCoefficient Cs (gmt20WardInteraction (P.toWard lam) L hL N) k =
      ((lam * P.Z^2 : ℝ) : ℂ)^k •
        diracSuccessiveConnectedCoefficient Cs (carrierQuarticForm hL N) k := by
  rw [gmt20WardInteraction_toWard_eq hL N P lam, referencePlanar_successiveConnected_smul]

end TiltedIsing.Impl.RG
