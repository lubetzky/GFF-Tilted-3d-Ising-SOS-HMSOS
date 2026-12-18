-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowFourierCutoff
public import TiltedIsing.Impl.RG.JetKernelLowRestSpectrum
public import TiltedIsing.Impl.RG.JetKernelSymbolClasses
public import TiltedIsing.Impl.RG.JetKernelMomentumRepresentative
import Mathlib.Tactic

/-! # Conserved anchor momentum in the low-form pairing

 Momentum selection is performed modulo the
reciprocal lattice after the anchor Fourier series is formed.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Undo the sign convention on a selected anchor momentum. -/
@[expose] def jetUnsignedCoordinates (α : Fin 4) (k : ℝ × ℝ) : ℂ :=
  ⟨jetLabelSign α * k.1, jetLabelSign α * k.2⟩

/-- The unsigned momentum restores exactly the selected signed momentum. -/
theorem jetSigned_unsignedCoordinates (α : Fin 4) (k : ℝ × ℝ) :
    jetSignedCoordinates α (jetUnsignedCoordinates α k) = k := by
  fin_cases α <;> simp [jetSignedCoordinates, jetUnsignedCoordinates, jetLabelSign]

/-- Selection preserves the Euclidean momentum radius. -/
theorem jetUnsignedCoordinates_norm (α : Fin 4) (k : ℝ × ℝ) :
    ‖jetUnsignedCoordinates α k‖ = momentumNorm k := by
  rw [← jetSignedCoordinates_euclidean_norm α, jetSigned_unsignedCoordinates]

/-- The physical sign is additive, including both Fermi and low momenta. -/
theorem jetInfraredSignedMomentum_add (α : Fin 4) (k q : ℝ × ℝ) :
    infraredSignedMomentum α (k + q) =
      infraredSignedMomentum α k + infraredSignedMomentum α q := by
  unfold infraredSignedMomentum
  split_ifs <;> simp [add_comm]

/-- Signed real coordinates match the source's signed physical convention. -/
theorem jetInfraredSignedMomentum_coordinates (α : Fin 4) (q : ℂ) :
    infraredSignedMomentum α (q.re, q.im) = jetSignedCoordinates α q := by
  unfold infraredSignedMomentum jetSignedCoordinates jetLabelSign
  split_ifs <;> simp [add_comm]

/-- Reciprocal anchor selection and low support supply an actual point
of the full physical carrier, with all Fermi phases retained. -/
theorem jetPhysicalCarrier_selectedAnchor {p : Fin 2 → ℝ × ℝ} {R : ℝ}
    {n : ℕ} (α : Fin (n + 1) → Fin 4) (q : Fin n → ℂ) (k : ℝ × ℝ)
    (hk : momentumNorm k ≤ R) (hq : ∀ i, ‖q i‖ ≤ R)
    (hrec : InfraredReciprocalMomentum
      (-(jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) +
        jetRestMomentum α q) - k)) :
    JetPhysicalCarrier p R α (fun i =>
      (((Fin.cons (jetUnsignedCoordinates (α 0) k) q : Fin (n + 1) → ℂ) i).re,
        ((Fin.cons (jetUnsignedCoordinates (α 0) k) q : Fin (n + 1) → ℂ) i).im)) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero, ← jetComplexCoordinates_norm, Complex.eta,
        jetUnsignedCoordinates_norm] using hk
    · simpa only [Fin.cons_succ, ← jetComplexCoordinates_norm, Complex.eta] using hq j
  · have hh := jetReciprocalMomentum_neg hrec
    have he : ∑ i, infraredPhysicalMomenta p α (fun i =>
        (((Fin.cons (jetUnsignedCoordinates (α 0) k) q : Fin (n + 1) → ℂ) i).re,
          ((Fin.cons (jetUnsignedCoordinates (α 0) k) q : Fin (n + 1) → ℂ) i).im)) i =
        jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) +
          (k + jetRestMomentum α q) := by
      simp only [infraredPhysicalMomenta, jetInfraredSignedMomentum_add,
        jetInfraredSignedMomentum_coordinates, Finset.sum_add_distrib]
      congr 1
      rw [Fin.sum_univ_succ, Fin.cons_zero, jetSigned_unsignedCoordinates]
      rfl
    rw [he]
    convert hh using 1 <;> abel

end TiltedIsing.Impl.RG
