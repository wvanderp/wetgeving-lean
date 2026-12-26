import Basis.Kalender
import Rechtspraak.RechtbankRoermond.LoterijprijsBellaDorRb2002.Kader

/-!
# Rb. Roermond 19 december 2002: volgt de veroordeling uit de motivering?

Bron: [ECLI:NL:RBROE:2002:AF2186](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBROE:2002:AF2186).
-/

namespace Rechtspraak.LoterijprijsBellaDorRb2002

open Wetgeving

/-- Wat de rechtbank vaststelt. -/
@[overweging "4.2", overweging "4.6", overweging "4.7", overweging "4.11", overweging "4.15", overweging "4.16", overweging "4.17"]
def vaststellingen : Vaststellingen where
  couponOpTijd := some true            -- 4.2 en 4.3
  vergunning := some false             -- 4.6
  loterijIsSpel := some false          -- 4.7
  verbodRaaktInlegspel := some true    -- 4.11 en 4.15
  verbodRaaktGratisSpel := some false  -- 4.15
  metInleg := some false               -- 4.16
  kleineLettersBinden := some false    -- 4.17

/-- **De motivering draagt de veroordeling.** -/
theorem veroordeling_gedragen : draagkracht vaststellingen.aanvullingen toewijsbaar = .draagt := by decide

/-! ## Waar de beslissing op rust -/

/-- De uitleg van art. 7A:1825 BW is nodig: is een loterij wel een spel, dan verliest de winnares. -/
theorem lezing1825_nodig :
    draagkracht { vaststellingen with loterijIsSpel := some true }.aanvullingen toewijsbaar = .draagtNiet := by decide

/-- **Dat meedoen gratis was, beslist de zaak.** Met inleg was de overeenkomst volgens de rechtbank nietig en kreeg de winnares niets. -/
theorem gratis_nodig :
    draagkracht { vaststellingen with metInleg := some true }.aanvullingen toewijsbaar = .draagtNiet := by decide

/-- Zegt de rechter niet of er inleg was, dan is de motivering onvolledig. De rechtbank moest dus uitleggen waarom de bestelde kuur geen inleg was. -/
theorem inleg_moestBesproken :
    draagkracht { vaststellingen with metInleg := none }.aanvullingen toewijsbaar = .onvolledig := by decide

/-! ## Met het antwoord van de Hoge Raad uit 2026 -/

/-- HR 3 juli 2026, ECLI:NL:HR:2026:1159, rov. 3.3.2: de Wet op de kansspelen heeft "van aanvang af niet de strekking" gehad de geldigheid aan
te tasten van overeenkomsten met een aanbieder zonder vergunning. De zaak ging over online kansspelen. -/
def metHR2026 : Vaststellingen :=
  { vaststellingen with verbodRaaktInlegspel := some false, verbodRaaktGratisSpel := some false, metInleg := none }

/-- **Met dat antwoord maakt het niet meer uit of meedoen gratis was.** De uitkomst blijft dezelfde, langs een kortere weg. -/
theorem hr2026_inlegOnbelangrijk : draagkracht metHR2026.aanvullingen toewijsbaar = .draagt := by decide

/-- Alles hangt dan af van art. 7A:1825 BW. Valt een loterij daar wel onder, zoals rov. 3.1.2 van de Hoge Raad is te lezen, dan is de overeenkomst
geldig maar de prijs niet op te eisen. -/
theorem hr2026_hangtAfVan1825 :
    draagkracht { metHR2026 with loterijIsSpel := none }.aanvullingen toewijsbaar = .onvolledig ∧
      draagkracht { metHR2026 with loterijIsSpel := some true }.aanvullingen toewijsbaar = .draagtNiet := by decide

/-! ## Datums en bedrag -/

/-- Rov. 4.2: ontvangen op 12 januari 2001 en zeven dagen de tijd, dus uiterlijk 19 januari. -/
@[overweging "4.2"]
theorem uitersteInzending : (Datum.mk 2001 1 12).nr + 7 = (Datum.mk 2001 1 19).nr := by decide

/-- Het dictum: DM 50.000 is € 25.564,59 bij de vaste koers van 1,95583 mark per euro, naar beneden afgerond op centen. -/
theorem bedrag_dictum : 5000000 * 100000 / 195583 = 2556459 := by decide

end Rechtspraak.LoterijprijsBellaDorRb2002
