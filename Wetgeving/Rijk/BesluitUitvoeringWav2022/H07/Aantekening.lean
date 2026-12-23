import Basis.Verwijzing
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Besluit uitvoering Wav 2022, art. 7.1–7.7: wie de aantekening van vrije arbeid krijgt

Bron: BWBR0046078, toestand 1 januari 2024, geldend op 9 februari 2024.

Dit zijn de categorieën van art. 4 lid 2 c Wav. De aantekening zelf (art. 4 lid 1 Wav) staat op het
document; hier staat of zij moet worden afgegeven.
-/

namespace Wetgeving.BesluitUitvoeringWav2022

open Wetgeving.Vreemdelingenwet2000 (Beperking)

/-- Bij wie het gezinslid van art. 7.1 verblijft. -/
inductive Hoofdpersoon where
  /-- a 1°–5° en c: kennismigrant, blauwe kaart, overplaatsing, zelfstandige, art. 2.7, onderzoek. -/
  | bevoorrechteArbeidsmigrant
  /-- b 1°: Nederlander of gemeenschapsonderdaan. -/
  | nederlanderOfGemeenschapsonderdaan
  /-- b 2°: iemand met zelf een aantekening van vrije arbeid. -/
  | metAantekening
  /-- d: iemand met een humanitaire vergunning van art. 7.5. -/
  | humanitair
  | andere
  deriving DecidableEq, Repr

/-- Art. 7.1–7.7, voor een houder van een vergunning van art. 14 Vw. `eerderVrijeArbeid`: art. 7.2;
`zevenJaarZeevaartOfMijnbouw`: art. 7.3. -/
@[artikel "7.1", artikel "7.2", artikel "7.3", artikel "7.4", artikel "7.5", artikel "7.6", artikel "7.7"]
def art7_aantekening (b : Beperking) (hoofdpersoon : Hoofdpersoon)
    (eerderVrijeArbeid zevenJaarZeevaartOfMijnbouw : Bool) : Bool :=
  match b with
  | .gezinslid => hoofdpersoon != .andere || eerderVrijeArbeid || zevenJaarZeevaartOfMijnbouw
  | .zoekenNaarArbeid | .tijdelijkHumanitair | .nietTijdelijkHumanitair
  | .economischNietActief | .afwachtenNederlanderschap => true
  | _ => eerderVrijeArbeid || zevenJaarZeevaartOfMijnbouw

/-- Een buitenlandse student krijgt de aantekening niet: voor werk in de horeca is een
tewerkstellingsvergunning nodig. Na de studie, in het zoekjaar, wel. -/
example : art7_aantekening .studie .andere false false = false ∧
    art7_aantekening .zoekenNaarArbeid .andere false false = true := by decide

end Wetgeving.BesluitUitvoeringWav2022
