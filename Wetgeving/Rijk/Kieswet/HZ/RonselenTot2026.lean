import Wetgeving.Rijk.Kieswet.HZ.Strafbepalingen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Verval
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Deelneming

/-!
# Kieswet: ronselen tot 1 januari 2026 (art. Z 8 en Z 11, oud)

Bron: BWBR0004627, toestand 20 juni 2023. <https://wetten.overheid.nl/BWBR0004627/2024-02-09>

De Wet aanscherping strafbaarstelling ronselen (Stb. 2025, 272) heeft geen eigen overgangsrecht. Daarom beslist art. 1 Wetboek van
Strafrecht, dat ook voor strafbare feiten in andere wetten geldt (art. 91): een feit van vóór 1 januari 2026 is alleen strafbaar als het
dat toen al was, en dan met de lichtste straf. De oude regel telt dus nog mee.
-/

namespace Wetgeving.Kieswet

open Wetgeving.WetboekVanStrafrecht (Duur Boetecategorie Feitsoort Strafbedreiging gevangenisOfBoete hechtenisOfBoete art1_lid2_toepasselijk
  Verjaringsfeit Pogingsfeiten maand)

/-- Art. Z 8, oud: "stelselmatig personen aanspreekt of anderszins persoonlijk benadert" om het formulier op de stempas te tekenen en de
pas af te geven. Het verzoekschrift stond er niet in. -/
@[artikel "Z 8"]
def ronselenTot2026_vervuld (stelselmatig : Bool) (doel : Ronseldoel) : Bool := stelselmatig && doel == .stempasAfgeven

/-- Art. Z 8 en Z 11, oud: hechtenis van een maand of een boete van de derde categorie, en een overtreding. -/
@[artikel "Z 8", artikel "Z 11"]
def ronselenTot2026_straf : Strafbedreiging × Feitsoort := (hechtenisOfBoete (.maanden 1) .derde, .overtreding)

/-- Art. Z 8 en Z 11, nieuw, als strafbedreiging van het Wetboek van Strafrecht. -/
@[artikel "Z 8", artikel "Z 11"]
def ronselen_straf : Strafbedreiging × Feitsoort := (gevangenisOfBoete (maand 6) .derde, art_Z11_soort .ronselen)

/-- Een maat voor "de gunstigste bepaling": de langste vrijheidsstraf in dagen. De boete is gelijk gebleven. -/
def vrijheidsstrafDagen (s : Strafbedreiging × Feitsoort) : Nat :=
  let m := s.1.maxima s.2
  max (m.gevangenisstraf.getD 0) (m.hechtenis.getD 0)

/-- De strafbedreiging hierboven is die van `art_Z1_Z10_straf`. -/
theorem ronselen_straf_gelijk :
    art_Z1_Z10_straf .ronselen = (.gevangenisstraf (.maanden 6), .derde) ∧ ronselen_straf.1 = gevangenisOfBoete (Duur.maanden 6).inDagen .derde ∧ ronselen_straf.2 = .misdrijf := by decide

/-- **De dreiging is zes keer zo zwaar geworden**: van een maand hechtenis naar zes maanden gevangenis. -/
theorem ronselen_zesKeer : vrijheidsstrafDagen ronselenTot2026_straf = maand 1 ∧ vrijheidsstrafDagen ronselen_straf = 6 * vrijheidsstrafDagen ronselenTot2026_straf := by decide

/-- Welke straf dreigt voor ronselen op `feit`? `none`: niet strafbaar. Vóór 2026 moet ook de oude omschrijving zijn vervuld (art. 1 lid 1
Wetboek van Strafrecht); daarna telt alleen de nieuwe. -/
@[artikel "Z 8"]
def ronselen_opFeitdag (feit : Datum) (opzettelijk stelselmatig : Bool) (personen : Nat) (doel : Ronseldoel) :
    Option (Strafbedreiging × Feitsoort) :=
  if feit.nr < Datum.nr ⟨2026, 1, 1⟩ then
    if ronselenTot2026_vervuld stelselmatig doel then
      some (art1_lid2_toepasselijk vrijheidsstrafDagen ronselenTot2026_straf ronselen_straf true)
    else none
  else if art_Z8_vervuld opzettelijk personen doel then some ronselen_straf else none

/-- **Voor een feit van vóór 2026 blijft de oude, lichtere straf gelden**, wanneer de zaak ook voor de rechter komt. -/
theorem ronselen_oudFeit (feit : Datum) (h : feit.nr < Datum.nr ⟨2026, 1, 1⟩) (o : Bool) (n : Nat) :
    ronselen_opFeitdag feit o true n .stempasAfgeven = some ronselenTot2026_straf := by
  have hz : art1_lid2_toepasselijk vrijheidsstrafDagen ronselenTot2026_straf ronselen_straf true = ronselenTot2026_straf := by decide
  simp [ronselen_opFeitdag, h, ronselenTot2026_vervuld, hz]

/-- **Eén keer aanbellen is sinds 2026 genoeg.** De dag ervoor was dat nog niet strafbaar, en iemand een verzoekschrift laten indienen
evenmin, ook niet als het stelselmatig gebeurde. -/
theorem ronselen_verruimd :
    ronselen_opFeitdag ⟨2025, 12, 31⟩ true false 1 .stempasAfgeven = none ∧
    ronselen_opFeitdag ⟨2025, 12, 31⟩ true true 50 .verzoekschriftIndienen = none ∧
    ronselen_opFeitdag ⟨2026, 1, 1⟩ true false 1 .stempasAfgeven = some ronselen_straf ∧
    ronselen_opFeitdag ⟨2026, 1, 1⟩ true false 1 .verzoekschriftIndienen = some ronselen_straf := by decide

/-- Hoe lang justitie heeft om te vervolgen, in jaren (art. 70 Wetboek van Strafrecht). Het artikelnummer telt daar alleen bij seksuele
misdrijven en staat hier dus voor niets. -/
def ronselenVerjaring (s : Strafbedreiging × Feitsoort) : Option Nat :=
  ({ artikel := sr!"1", soort := s.2, maxima := s.1.maxima s.2 } : Verjaringsfeit).termijn

/-- **Dat ronselen nu een misdrijf is, doet meer dan de straf verhogen.** Het verjaart na zes jaar in plaats van drie, en een poging is nu
ook strafbaar. -/
theorem ronselen_alsMisdrijf :
    ronselenVerjaring ronselenTot2026_straf = some 3 ∧ ronselenVerjaring ronselen_straf = some 6 ∧
    ({ soort := ronselenTot2026_straf.2, straf := ronselenTot2026_straf.1, beginVanUitvoering := true } : Pogingsfeiten).poging = false ∧
    ({ soort := ronselen_straf.2, straf := ronselen_straf.1, beginVanUitvoering := true } : Pogingsfeiten).poging = true := by decide

end Wetgeving.Kieswet
