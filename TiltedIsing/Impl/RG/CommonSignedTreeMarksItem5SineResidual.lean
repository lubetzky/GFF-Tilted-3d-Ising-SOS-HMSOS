-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ResidualEntry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SineChange

import Mathlib.Tactic

/-! # Relative Gram costs after the signed sine displacement sum -/

public section

open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

/-- Move one Gram vector by the signed displacement of its fixed axis. -/
@[expose] noncomputable def item5SineGramVector {E : Type*} [AddGroup E] [SMul ℝ E]
    (f : Pt → E) (a : Option (Fin 2)) (x : Pt) : E :=
  a.elim (f x) (fun α => sineCentral α f x)

/-- Center both ends of one covariance entry on a complete sine label. -/
@[expose] noncomputable def item5SineGramMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {q : ℕ} (a b : Fin q → Option (Fin 2)) (x y : Fin q → Pt)
    (F G : Fin q → Pt → E) : Matrix (Fin q) (Fin q) ℂ :=
  fun k l => ∑ p : Bool, ∑ r : Bool, (sineWickWeight (a k) p : ℂ) *
    (sineWickWeight (b l) r : ℂ) *
      ⟪F k (sineWickSite (a k) (x k) p), G l (sineWickSite (b l) (y l) r)⟫_ℂ

private theorem item5_sineGramMatrix_eq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {q : ℕ} (a b : Fin q → Option (Fin 2)) (x y : Fin q → Pt)
    (F G : Fin q → Pt → E) :
    item5SineGramMatrix a b x y F G =
      (fun k l => ⟪item5SineGramVector (F k) (a k) (x k),
        item5SineGramVector (G l) (b l) (y l)⟫_ℂ) := by
  funext k l
  exact sineWickPairing_eq_inner (a k) (b l) (F k) (G l) (x k) (y l)

/-- The interpolated cofactor estimate at a fixed complete sine label.
Here both endpoint covariances have already been summed over the
signed displacements. Their surviving Gram factors are the norms
of the centered vectors. The two Gram spaces may be different. -/
theorem item5_sineResidualEntry_integral_norm_le
    {V H K : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {q d : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V) (u : S → ℝ)
    (h : ContractionHistory q S.toList.length)
    (a a' : Fin q → Option (Fin 2)) (x y : Fin q → Pt)
    (L R : Fin q → Pt → H) (L' R' : Fin q → Pt → K)
    (B C : Fin q → ℝ)
    (e : Fin (d + 1) ≃ Fin (q - S.toList.length)) (i j : Fin (d + 1)) :
    let M := (wickResidualMatrix S b w (item5SineGramMatrix a a' x y L R) u h).submatrix e e
    let M' := (wickResidualMatrix S b w (item5SineGramMatrix a a' x y L' R') u h).submatrix e e
    (∀ k, ‖item5SineGramVector (L k) (a k) (x k)‖ ≤ B k) → (∀ k, ‖item5SineGramVector (L' k) (a k) (x k)‖ ≤ B k) →
    (∀ k, ‖item5SineGramVector (R k) (a' k) (y k)‖ ≤ C k) → (∀ k, ‖item5SineGramVector (R' k) (a' k) (y k)‖ ≤ C k) →
    ‖∫ t in (0 : ℝ)..1, jetGramEntryMark (M + (t : ℂ) • (M' - M)) (M' - M) i j‖ ≤
      ‖(M' - M) i j‖ * ((∏ k, B (contractionResidualBlack h (e (i.succAbove k)))) *
        ∏ k, C (contractionResidualWhite h (e (j.succAbove k)))) := by
  intro M M' hL hL' hR hR'
  simpa only [M, M', item5_sineGramMatrix_eq_inner] using
    (item5_wickResidualEntry_integral_norm_le S b w u h
      (fun k => item5SineGramVector (L k) (a k) (x k))
      (fun k => item5SineGramVector (R k) (a' k) (y k))
      (fun k => item5SineGramVector (L' k) (a k) (x k))
      (fun k => item5SineGramVector (R' k) (a' k) (y k)) B C hL hL' hR hR' e i j)

end TiltedIsing.Impl.RG.Packet3
