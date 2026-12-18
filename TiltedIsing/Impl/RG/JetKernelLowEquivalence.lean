-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowForm
import Mathlib.Tactic

/-!
# Equivalence of jet kernels on actual low families

 Equivalence is defined by equality of
the actual factorial-normalized forms. The spectral symbol is not
used as its definition.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Equality of forms on all low families whose first family supplies
the freely summed anchor. Alternation transports this to any chosen
summable occurrence. -/
@[expose] def JetKernel.LowEquivalent {p : Fin 2 → ℝ × ℝ}
    (R : ℝ) (K L : JetKernel p) : Prop :=
  ∀ (n : ℕ) (φ : JetLowFamily R (n + 2)), φ.SummableFirst → K.lowForm n φ = L.lowForm n φ

/-- Equality on low families is reflexive. -/
theorem JetKernel.LowEquivalent.refl {p : Fin 2 → ℝ × ℝ} (R : ℝ) (K : JetKernel p) :
    K.LowEquivalent R K := fun _ _ _ => rfl

/-- Equality on low families is symmetric. -/
theorem JetKernel.LowEquivalent.symm {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L : JetKernel p}
    (h : K.LowEquivalent R L) : L.LowEquivalent R K := fun n φ hφ => (h n φ hφ).symm

/-- Equality on low families is transitive. -/
theorem JetKernel.LowEquivalent.trans {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L M : JetKernel p}
    (h : K.LowEquivalent R L) (h' : L.LowEquivalent R M) : K.LowEquivalent R M :=
  fun n φ hφ => (h n φ hφ).trans (h' n φ hφ)

/-- A low function is also low on any larger spectral ball. The
spectral measure, density and all actual values are unchanged. -/
@[expose] def JetLowFunction.weaken {R S : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (hRS : R ≤ S) : JetLowFunction S α where
  spectralMeasure := φ.spectralMeasure
  finite := φ.finite
  density := φ.density
  density_integrable := φ.density_integrable
  support := φ.support.mono (fun _ hq => hq.trans hRS)

/-- Spectral support inclusion preserves all lattice jet values. -/
theorem JetLowFunction.weaken_jet_value {R S : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (hRS : R ≤ S) (m : JetMultiIndex) (x : ℂ) :
    ((φ.weaken hRS).jet m).value x = (φ.jet m).value x := by
  rw [jet, jet]
  have he (us : List ℂ) :
      ((φ.weaken hRS).iteratedDirectional us).value x = (φ.iteratedDirectional us).value x := by
    induction us generalizing φ with
    | nil => rfl
    | cons u us ih =>
      change (((φ.directional u).weaken hRS).iteratedDirectional us).value x = _
      exact ih (φ.directional u)
  exact he _

/-- Equivalence at a larger low ball implies equivalence at every
smaller ball; this is the scale-restriction property of the class. -/
theorem JetKernel.LowEquivalent.mono {p : Fin 2 → ℝ × ℝ} {R S : ℝ}
    {K L : JetKernel p} (h : K.LowEquivalent S L) (hRS : R ≤ S) : K.LowEquivalent R L := by
  intro n φ hφ
  let ψ : JetLowFamily S (n + 2) := fun i α => (φ i α).weaken hRS
  have hv (i : Fin (n + 2)) (a : JetLeg) (x : ℤ × ℤ) :
      ψ.jetValue i a x = φ.jetValue i a x :=
    (φ i a.1).weaken_jet_value hRS a.2 _
  have hψ : ψ.SummableFirst := by
    intro a
    simpa only [hv] using hφ a
  have hh := h n ψ hψ
  simpa only [JetKernel.lowForm, hv] using hh

end TiltedIsing.Impl.RG
