-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowContactRestore
public import TiltedIsing.Impl.Reference.RecursiveShellReadout
import all TiltedIsing.Impl.Reference.ReceivingContractions

/-! # Masked reconstruction after ordinary finite-window localization -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

/-- The grouped local atoms restore the pieces removed by Taylor
localization. Subtracting the finite-window kinetic atoms then yields the
prepared coefficient on the next receiving mask. -/
theorem finiteWindowOrdinaryTrim_coord_eq_of_raw_hasSum
    {I : Type} (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
    (w : Window) (g : ℝ) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)))
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (V i).variation]
    (Z : Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let geom := nativePositionTrimGeometryT T R hR
    let Q := nativeReceivingLowModeProjection c w.L (j+1)
    let Q₀ := nativeReceivingLowModeProjection c w.L j
    let read := (basis _).coord u
    let z := zAt w g (j+1)
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let scale (n : ℕ) := (1+z)⁻¹ ^ (n/2)
    let contact (i : I) (l : NativePositionLocalLabel 0) :=
      nativePositionContactAmplitude (trim i) geom (β i) (1+z) (V i) l
    let localRead (l : NativePositionLocalLabel 0) := (T : ℂ)^2 *
      nativeOrdinaryLabelledRetainedRead c w.L T a read (nativePositionLocalWordLabels.colors 0 l)
        (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
    (∀ A, read (Q A) = read A) →
    (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V i).variation) < ⊤) →
    (∀ i b, IsFiniteMeasure ((trim i).measure geom (V i) b).variation) →
    (∀ l, Summable (fun i => contact i l)) →
    HasSum (fun i => scale (f i) * read (Q₀ (nativeSuccessorPairedJetWord c w.L T a (β i)
      (dirs i) (V i)))) (scale u.card * read Z) →
    let branch (i : I) := ∑ b, read (Q₀ (nativeSuccessorPairedJetWord c w.L T a (β i)
      ((trim i).directions b) (scale (f i) • (trim i).measure geom (V i) b)))
    Summable branch ∧
      (∑' i, branch i) +
        (∑ l, localRead l * ((∑' i, contact i l) - finiteWindowKineticContacts z 0 l)) =
        read (Q (gmt20NativeShellInput P c w.L z Z)) := by
  classical
  intro c P T R hR hT ht hrt hhalf geom Q Q₀ read z a scale contact localRead
    hNeutral hMask hV hRows hContact hRaw branch
  let : Fact (0 < T) := ht
  let : Fact (0 < R*T) := hrt
  let : Fact (0 < (R/2)*T) := hhalf
  have hMask₀ (A : Alg (irDim c w.L)) : read (Q₀ A) = read A := by
    have hc : 0 < c := by
      have := packet7InitialRadius_half_pos w.D
      dsimp only [c]
      linarith
    rw [← hMask (Q₀ A)]
    change read (nativeReceivingLowModeProjection c w.L (j+1)
      (nativeReceivingLowModeProjection c w.L j A)) = read A
    rw [nativeReceivingLowModeProjection_succ_apply c w.L hc j, hMask]
  have hBranch : HasSum branch (scale u.card * read Z -
      ∑ l, localRead l * ∑' i, contact i l) :=
    finiteWindowReceivingTrim_hasSum_of_raw_and_contacts (m := (0 : Fin 2))
      f dirs trim w g j κ hκ a β u V _ hNeutral hMask₀ hV hRows hContact hRaw
  let K := localQuadratic c w.L (fun _ => 0) (fun ω =>
    (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  have hKin : (∑ l, localRead l * finiteWindowKineticContacts z 0 l) = scale u.card * read K :=
    finiteWindowKineticContacts_coord_eq w g j u hNeutral
  refine ⟨hBranch.summable, ?_⟩
  rw [hBranch.tsum_eq, hMask, gmt20NativeShellInput, coord_rescaleEven, map_sub]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hKin]
  change scale u.card * read Z - _ + (_ - scale u.card * read K) =
    scale u.card * read Z - scale u.card * read K
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
