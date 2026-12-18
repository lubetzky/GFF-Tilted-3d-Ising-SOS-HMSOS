-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusCovariance
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSignedDefect
import Mathlib.Tactic

/-! # Finite Berezin rows on the regular physical covariance -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The covariance in the physical Berezin fields. The finite field
normalization of the determinant estimate is separate. -/
@[expose] noncomputable def physicalTorusPairing
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (l r : JetLeg × Q[Γ]) : ℂ :=
  let w := infraredLabelFlavor l.1.1
  if l.1.1.val % 2 = 0 ∧ r.1.1.val % 2 = 1 ∧ w = infraredLabelFlavor r.1.1 then
    physicalTorusGaugeShell Γ (τ w) A j h w l.1.2 r.1.2 (l.2-r.2)
  else 0

/-- The differentiated regular covariance in the unit coordinates of
the finite-volume BBF estimate. Each flavor has its own residual twist. -/
noncomputable def physicalTorusUnitPairing
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (c : ℝ) (l r : JetLeg × Q[Γ]) : ℂ :=
  let s := infraredScale A.shell j
  ((c * s^(l.1.2.order + r.1.2.order) : ℝ) : ℂ)⁻¹ * physicalTorusPairing Γ τ A j h l r

/-- The actual regular-mode pairing can be used in each finite BBF row. -/
theorem physicalTorusUnitPairing_eq_grid
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (c : ℝ) :
    let D := physicalNativeShellChart A
    physicalTorusUnitPairing Γ τ A j h c =
      finiteVolumeJetBBFUnitPairing Γ τ (criticalComplexShells D (physicalShellRatio h) false j)
        (infraredScale D.shell j) c := by
  intro D
  funext l r
  simp only [physicalTorusUnitPairing, physicalTorusPairing, physicalTorusGaugeShell_eq_grid,
    finiteVolumeJetBBFUnitPairing]
  split
  · rfl
  · simp only [*, ite_false, mul_zero]

/-- The signed evaluator on the regular torus is the finite Berezin
cumulant on the same regular covariance, at each selected row window. -/
theorem physicalTorusFiniteStep_eq_cumulant {n : ℕ} {I : Type*}
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (rows : Finset I) (datum : I → FiniteDatum JetLeg Q[Γ] n)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :
    let g := physicalTorusPairing Γ τ A j h
    finiteStep g rows datum α x =
      jetKernelOneStepAlternating (fun β y =>
        ∑ i ∈ rows, let d := datum i
          d.weight * jetKernelOneStepFiniteContraction d.family g d.window d.input β y) α x :=
  finiteStep_eq_cumulant (physicalTorusPairing Γ τ A j h) rows datum α x

/-- The residual determinant on the actual regular modes differs from
the fixed-lift bulk determinant by the signed sum over nonzero image
vectors. The retained tree and occurrence history are identical. -/
theorem physicalTorusResidualDet_sub_eq_winding_of_shellBounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (hist : ConditionalRenormalizedTreesHistoryCoordinates k)
    (κ c₁ cΓ cGram : ℝ)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart A) k < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart A) k κ c₁ cΓ
      (criticalComplexShells (physicalNativeShellChart A) (physicalShellRatio hist) false k))
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (t : S → ℝ)
    (l m : Fin q → JetLeg × (ℤ × ℤ)) :
    let D := physicalNativeShellChart A
    let g := criticalComplexShells D (physicalShellRatio hist) false k
    let s := infraredScale D.shell k
    let F := fun a b : JetLeg => fun z : ℤ × ℤ => τ (infraredLabelFlavor a.1) z *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (a, z) (b, 0)
    let J : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      physicalTorusUnitPairing Γ τ A k hist (cGram * s)
        ((l i).1, ((l i).2 : Q[Γ])) ((m j).1, ((m j).2 : Q[Γ]))
    let G : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      F (l i).1 (m j).1 ((l i).2 - (m j).2)
    let L := fun i => l (contractionResidualBlack h i)
    let R := fun j => m (contractionResidualWhite h j)
    let W := wickResidualMatrix S b w (fun _ _ => 1) t h
    let row := fun i j (γ : Γ) => W i j *
      F (L i).1 (R j).1 (((L i).2 - (R j).2) + γ.val)
    (wickResidualMatrix S b w J t h).det - (wickResidualMatrix S b w G t h).det =
      ∑ σ : Equiv.Perm (Fin (q - S.toList.length)), Equiv.Perm.sign σ •
        ∑' γ : Fin (q - S.toList.length) → Γ, if γ = 0 then 0 else ∏ j, row (σ j) j (γ j) := by
  intro D g s
  simp_rw [physicalTorusUnitPairing_eq_grid]
  exact sourceRGShellBounds_residualDet_sub_eq_winding Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg S b w h t l m

end TiltedIsing.Impl.RG.Packet3

