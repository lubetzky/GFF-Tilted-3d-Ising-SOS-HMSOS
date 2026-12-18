-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePeriodicHistoryReanchor
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartObservationFaithful

/-! # Observations in coordinates relative to the common anchor -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Change the origin of a complete chart observation. Mapping at each
finite-set level preserves both groupings and all relative cube coordinates. -/
def interfaceChartObservationRelative (root : Cube) :
    Finset (Finset (Finset (Finset Cube))) → Finset (Finset (Finset (Finset Cube))) :=
  Finset.image (Finset.image (Finset.image (Finset.image (· - root))))

/-- Changing the origin does not identify any distinct encoded observations. -/
theorem interfaceChartObservationRelative_injective (root : Cube) :
    Function.Injective (interfaceChartObservationRelative root) :=
  Finset.image_injective
    (Finset.image_injective (Finset.image_injective
      (Finset.image_injective (fun _ _ h => sub_left_inj.mp h))))

private theorem chartRelative_filter_translate {n a b : ℕ+}
    (ch : InterfaceHistoryChart n a b) (root d : Cube) (P : Cube → Prop) :
    (((ch.translate d).W.filter (fun c => P (c - d))).image (· - (root + d))) =
      (ch.W.filter P).image (· - root) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨c, ⟨hW, hp⟩, rfl⟩
    have hw : c - d ∈ ch.W := (ch.mem_translate_sheet_iff d (c - d)).mp (by
      rwa [sub_add_cancel])
    exact ⟨c - d, ⟨hw, hp⟩, by abel⟩
  · rintro ⟨c, ⟨hW, hp⟩, rfl⟩
    refine ⟨c + d, ⟨(ch.mem_translate_sheet_iff d c).mpr hW, ?_⟩, by abel⟩
    rwa [add_sub_cancel_right]

/-- Simultaneously moving a changed-cube set and its origin gives the
same finite set of relative coordinates. -/
theorem interfaceChartRelativeChanges_translate {n a b : ℕ+} {φ : PlanarFootprintReference}
    (ch : InterfaceHistoryChart n a b) (H : InterfaceFinitePlanarHistory φ)
    (root d : Cube) :
    (((ch.translate d).W.filter (fun c =>
        (H.shift (-d)).interface.1 c ≠ (planarHistory_referenceShift (-d) φ).spin c)).image
      (· - (root + d))) =
    (ch.W.filter (fun c => H.interface.1 c ≠ φ.spin c)).image (· - root) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨c, ⟨hW, hchg⟩, rfl⟩
    have hw : c - d ∈ ch.W := (ch.mem_translate_sheet_iff d (c - d)).mp (by
      rwa [sub_add_cancel])
    change H.interface.1 (c + -d) ≠ φ.spin (c + -d) at hchg
    exact ⟨c - d, ⟨hw, by simpa only [sub_eq_add_neg] using hchg⟩, by abel⟩
  · rintro ⟨c, ⟨hW, hchg⟩, rfl⟩
    refine ⟨c + d, ⟨(ch.mem_translate_sheet_iff d c).mpr hW, ?_⟩, by abel⟩
    change H.interface.1 (c + d + -d) ≠ φ.spin (c + d + -d)
    rwa [add_neg_cancel_right]

/-- The physical atom code in anchor-relative coordinates commutes with
reanchoring the chart and the actual isolated history. -/
theorem interfaceChartAtomRelative_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) (root : Cube) (K : ℤ)
    (z : @InterfaceProposedGroupHistory n a b φ hφ) :
    let d := sosMixedLiftTranslation K
    (interfaceChartAtomCode (ch.translate d) (z.diagonalTranslate K)).image (· - (root + d)) =
    (interfaceChartAtomCode ch z).image (· - root) := by
  intro d
  have eq := chartRelative_filter_translate ch root d (fun c => z.history.interface c ≠ φ.1 c)
  apply Finset.ext
  intro x
  simpa only [interfaceChartAtomCode, Finset.mem_image, Finset.mem_filter,
    InterfaceProposedGroupHistory.diagonalTranslate, CompleteInterfaceHistory.diagonalTranslate,
    sosMixedLiftTranslateReference_val, sosMixedLiftTranslateConfiguration_apply]
    using Finset.ext_iff.mp eq x

/-- Once the physical group collections correspond under translation,
their complete nested codes agree in anchor-relative coordinates. -/
theorem interfaceChartObservationRelative_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) (root : Cube) (K : ℤ)
    (G : Finset (Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ)))) :
    let d := sosMixedLiftTranslation K
    let G' := G.image (Finset.image (Finset.image (fun z => z.diagonalTranslate K)))
    interfaceChartObservationRelative (root + d)
      (interfaceChartObservationCode (ch.translate d) G') =
    interfaceChartObservationRelative root (interfaceChartObservationCode ch G) := by
  intro d G'
  simp only [interfaceChartObservationRelative, interfaceChartObservationCode, G',
    Finset.image_image]
  congr 1
  funext g
  simp only [Function.comp_apply, Finset.image_image]
  congr 1
  funext D
  simp only [Function.comp_apply, Finset.image_image]
  congr 1
  funext z
  exact interfaceChartAtomRelative_diagonalTranslate ch root K z

end
end TiltedIsing.Impl.Interface
