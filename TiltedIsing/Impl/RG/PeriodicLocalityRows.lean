-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityIntrinsicActivity
public import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes

/-! # Intrinsic wall rows and choices of transverse lift

See the proof of Lemma 4.10 [`lem:periodic-locality`]: complete walls are read from their two endpoint heights.
A common diagonal shift fixes the row in diagonal coordinates, while a
physical period translates it by the corresponding diagonal period.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Complete wall rows are unchanged by the intrinsic diagonal shift. -/
theorem periodicReference_wallRow_intrinsicShift {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (K : ℤ) (x : HexCoord) (d : Fin 2)
    (hx : ψ.height (x + (K, K)) = φ.height x + K)
    (hy : ψ.height (sortingNeighbor x d + (K, K)) = φ.height (sortingNeighbor x d) + K) :
    ψ.wallRow (x + (K, K)) d = φ.wallRow x d := by
  have hn : sortingNeighbor (x + (K, K)) d = sortingNeighbor x d + (K, K) := by
    fin_cases d <;> ext <;> simp [sortingNeighbor, Prod.add_def] <;> ring
  simp only [PeriodicFootprintReference.wallRow, hn, hx, hy]
  congr 1
  · split_ifs <;> ext <;> simp [Prod.add_def] <;> ring
  · congr 1
    ring

/-- Changing the chosen lift of a sorting column translates its complete
wall by the prescribed diagonal period, preserving its length. -/
theorem periodicReference_wallRow_period {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) (x : HexCoord) (d : Fin 2) :
    φ.wallRow (x + transversePeriods n Θ₁ Θ₂ p) d =
      translatedRow (diagonalPeriods n Θ₁ Θ₂ p) (φ.wallRow x d) := by
  have hn : sortingNeighbor (x + transversePeriods n Θ₁ Θ₂ p) d =
      sortingNeighbor x d + transversePeriods n Θ₁ Θ₂ p := by
    fin_cases d <;> ext <;> simp [sortingNeighbor, Prod.add_def] <;> ring
  have hx := periodicSortingHeight_period n Θ₁ Θ₂ φ x p
  have hy := periodicSortingHeight_period n Θ₁ Θ₂ φ (sortingNeighbor x d) p
  simp only [PeriodicFootprintReference.wallRow, translatedRow, hn, hx, hy]
  congr 1
  · split_ifs <;> ext <;>
      simp [Prod.add_def, transversePeriods_apply, diagonalPeriods_apply, physicalPeriods] <;>
      ring
  · congr 1
    ring

end
end TiltedIsing.Impl.RG
