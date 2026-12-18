-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SosRgTemperatureTori
public import TiltedIsing.Impl.Sos.CanonicalFermionsRGCarriers

/-! # Native SOS coefficients on each admitted temperature domain -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos
open scoped ENNReal

/-- The shape determines its presentation in the physical diagonal basis.
The diagonal scale and the two off-diagonal entries are the period data. -/
theorem sosRgDiagonalShape_injective :
    Function.Injective (fun p : ℕ+ × ℕ+ × ℕ+ => hmsosRgTorusShape p.1 p.2.1 p.2.2) := by
  rintro ⟨n, a, b⟩ ⟨m, u, v⟩ h
  have hn : n = m := congrArg RGTorusShape.scale h
  have ha : ((a : ℕ) : ℤ) = ((u : ℕ) : ℤ) := congrArg (fun T => T.basis.c) h
  have hb : ((b : ℕ) : ℤ) = ((v : ℕ) : ℤ) := congrArg (fun T => T.basis.b) h
  exact Prod.ext hn
    (Prod.ext (Subtype.ext (Int.ofNat.inj ha)) (Subtype.ext (Int.ofNat.inj hb)))

/-- The canonical SOS coefficient and its thin and fat envelopes, using
the actual physical pattern on each admitted torus. -/
noncomputable def sosRgTemperatureTorusParts (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (β : ℝ) (cutoff : ℕ)
    (T : RGTorusShape) (hT : T ∈ sosRgTemperatureTori K β cutoff)
    (P : RGTorusPattern T) : ENNReal × ENNReal × ENNReal := by
  let p := Classical.choose hT
  have hp := Classical.choose_spec hT
  have hL := (congrArg (rgPeriodLattice ∘ RGTorusShape.basis) hp.2).symm.trans
    (hmsosRgPeriodBasis_lattice p.1 p.2.1 p.2.2)
  exact sosRGTorusParts K hK (Classical.choice hp.1.2.2) T hL P

private theorem sosRgTemperatureScales_eq
    {n a b : ℕ+} {β : ℝ} (B C : SosEnlargedCoefficientScales n a b β) : B = C := by
  cases B
  cases C
  rfl

/-- On a physical diagonal period the coefficient is exactly the native
SOS coefficient, independently of the chosen scale certificate. -/
theorem sosRgTemperatureTorusParts_diagonal
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) (cutoff : ℕ)
    (p : ℕ+ × ℕ+ × ℕ+) (hp : p ∈ sosRgTemperatureDiagonalTori K β cutoff)
    (B : SosEnlargedCoefficientScales p.1 p.2.1 p.2.2 β)
    (P : RGTorusPattern (hmsosRgTorusShape p.1 p.2.1 p.2.2)) :
    let T := hmsosRgTorusShape p.1 p.2.1 p.2.2
    let hT : T ∈ sosRgTemperatureTori K β cutoff := ⟨p, hp, rfl⟩
    sosRgTemperatureTorusParts K hK β cutoff T hT P =
      sosRGTorusParts K hK B T (hmsosRgPeriodBasis_lattice p.1 p.2.1 p.2.2) P := by
  intro T hT
  let q := Classical.choose hT
  have hq := Classical.choose_spec hT
  have he : q = p := sosRgDiagonalShape_injective hq.2
  unfold sosRgTemperatureTorusParts
  dsimp only
  have he' : ∀ (q : ℕ+ × ℕ+ × ℕ+) (hqp : q = p)
      (C : SosEnlargedCoefficientScales q.1 q.2.1 q.2.2 β)
      (hL : rgPeriodLattice T.basis = diagonalLattice q.1 q.2.1 q.2.2),
      sosRGTorusParts K hK C T hL P =
        sosRGTorusParts K hK B T (hmsosRgPeriodBasis_lattice p.1 p.2.1 p.2.2) P := by
    rintro q rfl C hL
    rw [sosRgTemperatureScales_eq C B]
  exact he' q he (Classical.choice hq.1.2.2) _

/-- The generic completion from the native SOS coefficients is positive
on every torus matching, including sectors without an SOS lift. -/
theorem sosRgTemperatureCompletion_pos (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (β : ℝ) (cutoff : ℕ)
    (T : RGTorusShape) (hT : T ∈ sosRgTemperatureTori K β cutoff)
    (M : Finset (RGTorusEdgeOrbit T)) :
    0 < rgTorusPatternCompletion
      (fun P => (sosRgTemperatureTorusParts K hK β cutoff T hT P).1.toReal) M := by
  classical
  let : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  unfold rgTorusPatternCompletion
  apply Finset.sum_pos'
  · intro C _
    exact Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  · refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simp [IsAllowedRGFamily]

end TiltedIsing.Impl.RG
