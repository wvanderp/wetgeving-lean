import Wetgeving.Europa.AVG.H02.Bewaren
import Wetgeving.Europa.AVG.H03.Inzage
import Wetgeving.Rijk.Grondwet.H01.Persoon
import Wetgeving.Rijk.UitvoeringswetAVG.H04.Journalistiek

/-!
# Art. 10 Grondwet en de Algemene verordening gegevensbescherming

Art. 10 lid 2 en 3 dragen de wetgever op om persoonsgegevens te beschermen, en om inzage en verbetering te regelen. Sinds 2018 staat het meeste daarvan in een Europese verordening. Of die telt als
"de wet" van art. 10, laten wij open; hier staat alleen wat zij regelt. Art. 16 AVG (rectificatie) staat nog niet in Lean.
-/

namespace Wetgeving.Grondwet

open AVG (Art15_Verwerking Art15_Antwoord art15_voldaan Gegeven magBewaren)

/-- Welke aanspraken van art. 10 lid 3 een antwoord op een inzageverzoek vervult: de kopie laat de gegevens zelf zien, de doeleinden en ontvangers het gebruik. -/
def aansprakenUitInzage (a : Art15_Antwoord) : List Gegevensaanspraak :=
  (if a.kopie then [.kennisnemingGegevens] else []) ++ if a.informatie.contains .doeleinden && a.informatie.contains .ontvangers then [.kennisnemingGebruik] else []

/-- **Inzage geeft twee van de drie aanspraken.** Een volledig antwoord volgens art. 15 AVG laat iemand kennisnemen van zijn gegevens en van het gebruik. Voor art. 10 lid 3 Grondwet is dat niet genoeg:
daar hoort een recht op verbetering bij. Met dat recht erbij is de regeling volledig. -/
theorem art10_lid3_inzageAlleen (v : Art15_Verwerking) (a : Art15_Antwoord) (g : Grondslag) (hv : v.verwerkt = true) (h : art15_voldaan v a = true) :
    art10_lid3_volledig g (aansprakenUitInzage a) = false ∧ art10_lid3_volledig g (.verbetering :: aansprakenUitInzage a) = Wetsterm.regelen.toegestaan g := by
  simp only [art15_voldaan, Bool.and_eq_true, hv, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have hd := h.2 .doeleinden (by decide)
  have ho := h.2 .ontvangers (by decide)
  simp only [AVG.art15_verschuldigd, hv, Bool.not_true, Bool.false_or] at hd ho
  have e : aansprakenUitInzage a = [.kennisnemingGegevens, .kennisnemingGebruik] := by
    unfold aansprakenUitInzage; rw [h.1.2, hd, ho]; rfl
  rw [e]
  cases g <;> decide

/-- **Wie gegevens langer bewaart dan nodig, schendt de regels waar art. 10 lid 2 om vraagt**, ook als hij ze ooit mocht vastleggen. Zonder regeling voldoet de wetgever niet aan zijn opdracht. -/
theorem art10_lid2_nietLangerDanNodig (b g u : Bool) : art10_lid2_persoonsgegevens.nageleefd none = false ∧ art10_lid2_persoonsgegevens.nageleefd (some .wet) = true ∧
    magBewaren { persoonsgegeven := true, bijzonder := b, grondslag := g, uitzonderingBijzonder := u, nogNoodzakelijk := false } = false := by cases b <;> cases g <;> cases u <;> decide

/-- **Ook tegenover een journalist blijft er bescherming over**, zoals art. 10 lid 2 vraagt. De Uitvoeringswet AVG haalt de informatieplicht en het recht op inzage weg, maar niet de eis van een grondslag. Het is een wet, dus de opdracht is vervuld. -/
theorem art10_lid2_journalistiek (b n : Bool) : art10_lid2_persoonsgegevens.nageleefd (some .wet) = true ∧
    UitvoeringswetAVG.art43_rechtmatig none b n = false ∧ UitvoeringswetAVG.art43_lid2_blijft 15 = false ∧ UitvoeringswetAVG.art43_lid2_blijft 6 = true := by
  cases b <;> cases n <;> decide

end Wetgeving.Grondwet
