-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointShellDatumMass
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumWeightedDefect
import Mathlib.Tactic

/-! # The lifted marked and bulk input rows for a single shell datum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- Put the absolute insertion row at the distinguished vertex and the
normalized, colour-masked bulk row at every ordinary vertex. This supplies
the row mass premises of the signed determinant bound in the proof of Lemma 5.47 [`lem:one-insertion-rg`].
The ordinary row is normalized by its complete word, regardless of how many
occurrences survive the shell. -/
theorem witnessEndpoint_shellDatumRows_mass
    {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ℓ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (heven : ∀ i, i ≠ root → Even (degree i + 2))
    (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, i ≠ root → (K i).FiniteAt (κ + ℓ) ρ s)
    (marked : (Fin (a.words root).length → JetLeg) → (Fin (a.words root).length → ℤ × ℤ) → ℂ)
    (B : ℝ) :
    let bulk (i : Fin (r + 1)) :=
      (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
        ((K i).maskedDegreeNorm (κ + ℓ) s (degree i) (jetKernelOneStepWordColorMask (col i))).toReal
    let V (i : Fin (r + 1)) :
        (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → ℤ × ℤ) → ℂ :=
      if h : i = root then h.symm ▸ marked else
        fun α x => witnessLastModeLiftedVacuumRow (K i) θ ρ s (degree i) (col i)
          (α ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm)
    let W (i : Fin (r + 1))
        (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
      (s ^ 2)⁻¹ * jetPositionWeight (κ + ℓ) s (fun j => (y.val j).2)
    let mass (z : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ *
        (jetPositionWeight (κ + ℓ) s (fun j => (z j).2 - (z (pivot root)).2) *
          jetKernelOneStepLineWeight κ s (-(z (pivot root)).2)) *
        ‖marked (fun j => (z j).1) (fun j => (z j).2)‖
    Summable mass → (∑' z, mass z) ≤ B →
    let charge (v : ℤ × ℤ) (i : Fin (r + 1)) :=
      if i = root then jetKernelOneStepLineWeight κ s (-v) else 1
    let T (v : ℤ × ℤ) (i : Fin (r + 1))
        (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
      W i y * (charge v i * ‖V i (fun j => (y.val j).1)
        (fun j => (y.val j).2 + if i = root then v else 0)‖)
    let M (v : ℤ × ℤ) (i : Fin (r + 1)) :=
      if i = root then ∑' y, T v i y else bulk i
    (∀ i, i ≠ root → ∀ α x t, V i α (fun j => x j + t) = V i α x) ∧
      (∀ v i, Summable (T v i)) ∧ (∀ v i, (∑' y, T v i y) ≤ M v i) ∧
      Summable (fun v => ∏ i, M v i) ∧
      (∑' v, ∏ i, M v i) ≤ B * (∏ i ∈ Finset.univ.erase root, bulk i) := by
  intro bulk V W mass hmass hB charge T M
  have hroot : V root = marked := by simp [V]
  have hV (i : Fin (r + 1)) (hi : i ≠ root) :
      V i = fun α x => witnessLastModeLiftedVacuumRow (K i) θ ρ s (degree i) (col i)
        (α ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm) :=
    dite_eq_right hi
  have hb (i : Fin (r + 1)) : 0 ≤ bulk i := by dsimp [bulk]; positivity
  have hrows (i : Fin (r + 1)) (hi : i ≠ root) :
      (Summable fun y => W i y * ‖V i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ∧
      (∑' y, W i y * ‖V i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) = bulk i := by
    simp only [hV i hi]
    exact witnessLastMode_liftedVacuumRow_mass_cast (K i) θ hθ (κ + ℓ) ρ s hρ hs
      (hK i hi) (degree i) (heven i hi) (col i) _ (hlen i) (pivot i)
  refine ⟨fun i hi α x t => ?_, ?_⟩
  · simp only [hV i hi]
    exact witnessLastModeLiftedVacuumRow_translate (K i) θ ρ s (degree i) (col i) _ _ t
  · exact witnessEndpoint_shellDatum_pivotMass a root pivot V κ ℓ s B bulk
      (fun i _ => hb i) (by simpa only [hroot] using hmass) (by simpa only [hroot] using hB)
      (fun i hi => (hrows i hi).1) (fun i hi => (hrows i hi).2.le)

end TiltedIsing.Impl.Transfer
