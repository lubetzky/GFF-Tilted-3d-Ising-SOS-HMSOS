-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFieldDivision
import TiltedIsing.Impl.Reference.PositionShellSectorReadout

/-! # Signed receiving series after the one-mark Taylor localization -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Each positive one-mark row contributes its divided Taylor branches
and the Dirac atom restored at the marked pin. -/
@[expose] noncomputable def finiteWindowOneMarkTrimBranch
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs) (G : NativePositionTrimGeometry)
    (ζ : ℂ) (U : VM f 1) : trim.Branch ⊕ Unit → (Fin f → List (Fin 2)) × VM f 1
  | .inl b => (trim.directions b, ζ⁻¹^(f/2) • trim.measure G U b)
  | .inr _ => (fun _ => [], VectorMeasure.dirac 0 (ζ⁻¹^(f/2) *
      match trim with
      | .marked .. => nativePositionTrimFirstContact G (.inr 0) U
      | _ => 0))

private theorem finiteWindowOneMarkTrim_fibre
    (w : Window) (g : ℝ) (j : ℕ) {f : ℕ} (κ R : ℝ) (hκ : 0 < κ) (hR : 0 < R)
    [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    [Fact (0 < (R/2)*(packet7InitialRadius w.D / 2*w.L))]
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (trim : NativePositionTrim f 1 dirs) (U : VM f 1) [IsFiniteMeasure U.variation]
    (q : Fin 1 → ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := nativePositionTrimGeometryT T R hR
    let ζ := 1 + zAt w g (j+1)
    let read (d : Fin f → List (Fin 2)) (V : VM f 1) :=
      (basis (irDim c w.L)).coord u (finiteWindowTransferWord w β d q V)
    let W := finiteWindowOneMarkTrimBranch trim G ζ U
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) < ⊤ →
    (∀ b, IsFiniteMeasure (trim.measure G U b).variation) →
    HasSum (fun b => read (W b).1 (W b).2) (ζ⁻¹^(u.card/2) * read dirs U) := by
  intro c T _ G ζ read W hNeutral hU hBranch
  have h := finiteWindowTransferWord_oneMarkTrim_restore_coord w g j β trim q R κ hR hκ U u
    hNeutral hU hBranch
  have hs : (∑ b : trim.Branch ⊕ Unit, read (W b).1 (W b).2) = ζ⁻¹^(u.card/2) * read dirs U := by
    rw [Fintype.sum_sum_type]
    simp only [W, finiteWindowOneMarkTrimBranch, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      one_nsmul]
    exact h
  exact hs ▸ hasSum_fintype _

/-- On a conserving coordinate, the full one-mark Taylor batch and its
restored contacts give the same signed receiving sum as the divided raw
rows. The absolute convergence of the enlarged batch follows from its
weighted native mass, with the original transfer on every branch. -/
theorem finiteWindowOneMarkTrim_hasSum_of_raw_and_mass
    {I : Type*} {f : I → ℕ} (hf : ∀ i, 0 < f i)
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ R : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R)
    [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    [Fact (0 < (R/2)*(packet7InitialRadius w.D / 2*w.L))]
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) 1 (dirs i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (q : Fin 1 → ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty)
    (Y : ℂ) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := nativePositionTrimGeometryT T R hR
    let ζ := 1 + zAt w g (j+1)
    let B := Σ i, (trim i).Branch ⊕ Unit
    let W (b : B) := finiteWindowOneMarkTrimBranch (trim b.1) G ζ (U b.1) b.2
    let d (b : B) := (W b).1
    let V (b : B) := (W b).2
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U i).variation) < ⊤) →
    (∀ i b, IsFiniteMeasure ((trim i).measure G (U i) b).variation) →
    (∀ b l, (d b l).length ≤ 2) →
    nativeJetFamilyMass (fun b : B => f b.1) T κ ρ (R/2) (R/2) d V < ⊤ →
    HasSum (fun i => ζ⁻¹ ^ (u.card/2) *
      (basis _).coord u (finiteWindowTransferWord w (β i) (dirs i) q (U i))) Y →
    HasSum (fun b : B => (basis _).coord u (finiteWindowTransferWord w (β b.1) (d b) q (V b)))
      Y := by
  classical
  intro c T _ G ζ B W d V hNeutral hU hBranch hd hMass hRaw
  let read (b : B) := (basis (irDim c w.L)).coord u
    (finiteWindowTransferWord w (β b.1) (d b) q (V b))
  let finiteRow (b : B) : IsFiniteMeasure (V b).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R/2) (R/2) hκ.le hρ
      (half_pos hR) (hf b.1) (d b) (V b) ((ENNReal.le_tsum b).trans_lt hMass)
  obtain ⟨E, hE, hBound⟩ := finiteWindowTransferWord_coord_envelope_of_mass w
    (fun b : B => f b.1) κ ρ (R/2) (R/2) hκ.le hρ (half_pos hR) u hu
    (fun b => β b.1) d hd V hMass
  have hAbs : Summable read :=
    (tsum_enorm_ne_top_iff_summable_norm.mp ((ENNReal.tsum_le_tsum (hBound q)).trans_lt hE).ne).of_norm
  have hRow (i : I) :
      HasSum (fun b : (trim i).Branch ⊕ Unit => read ⟨i,b⟩)
        (ζ⁻¹ ^ (u.card/2) * (basis (irDim c w.L)).coord u
          (finiteWindowTransferWord w (β i) (dirs i) q (U i))) := by
    exact finiteWindowOneMarkTrim_fibre w g j κ R hκ hR (β i) (dirs i) (trim i) (U i) q u
      hNeutral (hU i) (hBranch i)
  exact hRaw.sigma_of_hasSum hRow hAbs

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
