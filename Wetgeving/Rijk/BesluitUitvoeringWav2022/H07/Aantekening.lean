import Basis.Verwijzing
import Wetgeving.Rijk.BesluitUitvoeringWav2022.H06.Asiel

/-!
# Besluit uitvoering Wav 2022, art. 7.1–7.7 en 7.10: wie de aantekening van vrije arbeid krijgt

Bron: BWBR0046078, toestand 1 augustus 2026. <https://wetten.overheid.nl/BWBR0046078/2026-08-01>

Dit zijn de categorieën van art. 4 lid 2 c Wav. De aantekening zelf (art. 4 lid 1 Wav) staat op het
document; hier staat of zij moet worden afgegeven.
-/

namespace Wetgeving.BesluitUitvoeringWav2022

open Wetgeving.Vreemdelingenwet2000 (Beperking Verblijf)

/-- Bij wie het gezinslid van art. 7.1 verblijft. -/
inductive Hoofdpersoon where
  /-- a 1°, 2°, 4°, 5° en c: kennismigrant, blauwe kaart, overplaatsing, zelfstandige, onderzoek. -/
  | bevoorrechteArbeidsmigrant
  /-- a 3°: langdurig ingezetene met de vermelding "voormalig houder van een Europese blauwe kaart". Sinds 4 april 2025 (Stb. 2025, 87). -/
  | voormaligBlauweKaart
  /-- a 6°: werknemer van een startende onderneming (art. 2.7). `alBezig`: hij werkte daar al op 31 mei 2028. -/
  | startendeOnderneming (alBezig : Bool)
  /-- b 1°: Nederlander of gemeenschapsonderdaan. -/
  | nederlanderOfGemeenschapsonderdaan
  /-- b 2°: iemand met zelf een aantekening van vrije arbeid. -/
  | metAantekening
  /-- d: iemand met een humanitaire vergunning van art. 7.5. -/
  | humanitair
  | andere
  deriving DecidableEq, Repr

/-- Art. 7.1 met art. 13.3 lid 2 en 3: verblijf bij deze persoon geeft op dag `d` recht op de aantekening. -/
@[artikel "7.1", artikel "13.3" 3]
def Hoofdpersoon.telt (d : Dag) : Hoofdpersoon → Bool
  | .andere => false
  | .startendeOnderneming alBezig => art13_3_proefGeldt d alBezig
  | _ => true

/-- Art. 7.1–7.7, voor een houder van een vergunning van art. 14 Vw. `eerderVrijeArbeid`: art. 7.2;
`zevenJaarZeevaartOfMijnbouw`: art. 7.3; sinds 1 juli 2025 tellen
alle zeeschepen die de vlag van het Koninkrijk mogen voeren, niet alleen die in Nederland zijn geregistreerd (Stb. 2025, 131). -/
@[artikel "7.1", artikel "7.2", artikel "7.3", artikel "7.4", artikel "7.5", artikel "7.6", artikel "7.7"]
def art7_aantekening (d : Dag) (b : Beperking) (hoofdpersoon : Hoofdpersoon)
    (eerderVrijeArbeid zevenJaarZeevaartOfMijnbouw : Bool) : Bool :=
  match b with
  | .gezinslid => hoofdpersoon.telt d || eerderVrijeArbeid || zevenJaarZeevaartOfMijnbouw
  | .zoekenNaarArbeid | .tijdelijkHumanitair | .nietTijdelijkHumanitair
  | .economischNietActief | .afwachtenNederlanderschap => true
  | _ => eerderVrijeArbeid || zevenJaarZeevaartOfMijnbouw

/-- Een buitenlandse student krijgt de aantekening niet: voor werk in de horeca is een
tewerkstellingsvergunning nodig. Na de studie, in het zoekjaar, wel. -/
example (d : Dag) : art7_aantekening d .studie .andere false false = false ∧
    art7_aantekening d .zoekenNaarArbeid .andere false false = true := ⟨rfl, rfl⟩

/-- **Loopt de proef met startende ondernemingen af, dan verliest ook het gezin zijn vrije toegang tot werk.** Het gezin van iemand die al werkte, houdt haar een jaar langer. -/
theorem art7_1_gezinStartup (alBezig : Bool) :
    art7_aantekening (Datum.nr ⟨2028, 5, 31⟩) .gezinslid (.startendeOnderneming alBezig) false false = true ∧
      art7_aantekening (Datum.nr ⟨2028, 6, 1⟩) .gezinslid (.startendeOnderneming alBezig) false false = alBezig ∧
      art7_aantekening (Datum.nr ⟨2029, 6, 1⟩) .gezinslid (.startendeOnderneming alBezig) false false = false := by
  cases alBezig <;> decide +kernel

/-- Het gezin van een voormalig houder van een blauwe kaart staat er even goed voor als dat van iemand die de kaart nog heeft. -/
theorem art7_1_voormaligBlauweKaart (d : Dag) (e z : Bool) :
    art7_aantekening d .gezinslid .voormaligBlauweKaart e z = art7_aantekening d .gezinslid .bevoorrechteArbeidsmigrant e z := rfl

/-- **Bevinding: een aangewezen gezinslid mag werken, maar voor de aantekening op zijn document ontbreekt een grondslag.** Art. 7.10 stelt het gezin van bijvoorbeeld een
Britse grenswachter vrij van het verbod. De aantekening "arbeid vrij toegestaan" mag volgens art. 4 lid 2 van de wet "uitsluitend" aan genoemde groepen worden gegeven, en art. 7.1–7.7 noemen dit
gezin niet. De nota van toelichting (Stb. 2025, 87) zegt dat zij toch op het document komt. -/
theorem art7_10_zonderAantekening (vanaf d : Dag) (h : vanaf ≤ d) :
    let v : Verblijf := { status := .andere, vergunningen := [⟨.regulierBepaald .gezinslid, vanaf, none⟩] }
    vrijgesteldeCategorie v d { aangewezen7_10 := some .gezinslid } = true ∧ vrijgesteldeCategorie v d {} = false ∧
      art7_aantekening d .gezinslid .andere false false = false := by
  simp [vrijgesteldeCategorie, art7_10_vrijgesteld, art2_1_kennismigrant, art2_2_blauweKaart, art6_1_asiel, art6_5_tijdelijkeBescherming, heeft,
    Vreemdelingenwet2000.Vergunning.geldtOp, h, art7_aantekening, Hoofdpersoon.telt]

/-- Art. 7.6 (oud) met Stb. 2024, 83, art. IV: een vermogende vreemdeling krijgt de aantekening alleen nog als hij zijn vergunning voor 17 april 2024 kreeg of aanvroeg. Dat
geldt ook na een verlenging. -/
@[artikel "7.6"]
def art7_6_vermogendeVreemdeling (vergundOfAangevraagd : Dag) : Bool := decide (vergundOfAangevraagd < Datum.nr ⟨2024, 4, 17⟩)

/-- De economisch niet-actieve langdurig ingezetene houdt de aantekening, de vermogende vreemdeling die later kwam niet. -/
theorem art7_6_verschil (d : Dag) :
    art7_aantekening d .economischNietActief .andere false false = true ∧ art7_6_vermogendeVreemdeling (Datum.nr ⟨2024, 4, 16⟩) = true ∧
      art7_6_vermogendeVreemdeling (Datum.nr ⟨2024, 4, 17⟩) = false := ⟨rfl, by decide +kernel, by decide +kernel⟩

end Wetgeving.BesluitUitvoeringWav2022
