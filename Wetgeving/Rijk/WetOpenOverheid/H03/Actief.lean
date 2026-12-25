import Wetgeving.Rijk.WetOpenOverheid.H05.Openbaarheid
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Basis.Looptijd

/-!
# Wet open overheid, hoofdstuk 3 en art. 10.2–10.3: openbaar uit eigen beweging

Bron: BWBR0045754, toestand 2026-08-15.
<https://wetten.overheid.nl/BWBR0045754/2026-08-15>

De meeste onderdelen van art. 3.3 zijn nog niet in werking getreden; de geconsolideerde tekst noemt hun inhoud niet. Zij staan hier alleen
als vindplaats. Art. 3.4 staat in `H05/Openbaarheid.lean`; art. 3.5 (de begroting) is niet uitgewerkt.
-/

namespace Wetgeving.WetOpenOverheid

/-! ## De inspanningsverplichting (art. 3.1) -/

/-- Art. 3.1 lid 1: moet het bestuursorgaan de informatie uit zichzelf openbaar maken? Alleen als dat zonder onevenredige inspanning of kosten kan
en een redelijk belang dient. -/
@[artikel "3.1" 1]
def art3_1_moet (p : Passage) (zonderOnevenredigeInspanning redelijkBelang : Bool) : Bool :=
  zonderOnevenredigeInspanning && redelijkBelang && p.moetOpenbaar

/-- **Wat de overheid uit zichzelf moet geven, kun je ook opvragen. Omgekeerd niet:** bij een verzoek zijn veel werk en een gering belang geen
reden om te weigeren. -/
theorem art3_1_verzoekGaatVerder (p : Passage) :
    (∀ i b, art3_1_moet p i b = true → p.moetOpenbaar = true) ∧ art3_1_moet p false true = false ∧ art3_1_moet p true false = false := by
  refine ⟨fun i b h => ?_, by simp [art3_1_moet], by simp [art3_1_moet]⟩
  simp only [art3_1_moet, Bool.and_eq_true] at h
  exact h.2

/-- De voorbereiding van een openbaarmaking uit eigen beweging (art. 3.1 lid 2 tot en met 4). -/
@[artikel "3.1" 2, artikel "3.1" 3, artikel "3.1" 4]
structure Aankondiging where
  gedeeltelijk : Bool
  weglatingMeegedeeld : Bool
  bedenkingenVerwacht : Bool
  /-- Lid 3: belanghebbenden met bedenkingen konden binnen een termijn hun zienswijze geven. -/
  zienswijzeMogelijk : Bool
  /-- Lid 4: zij hoorden welke documenten wanneer openbaar worden. -/
  belanghebbendeIngelicht : Bool
  deriving DecidableEq, Repr

/-- Art. 3.1 lid 2 tot en met 4. Zijn er belanghebbenden, dan krijgen zij de mededeling altijd; de zienswijze is er alleen bij verwachte
bedenkingen. -/
@[artikel "3.1" 2, artikel "3.1" 3, artikel "3.1" 4]
def Aankondiging.inOrde (a : Aankondiging) (heeftBelanghebbende : Bool) : Bool :=
  (!a.gedeeltelijk || a.weglatingMeegedeeld) &&
    (!heeftBelanghebbende || (a.belanghebbendeIngelicht && (!a.bedenkingenVerwacht || a.zienswijzeMogelijk)))

/-- Wie bedenkingen heeft, wordt nooit verrast: hij kon vooraf reageren en kent de dag van openbaarmaking. -/
theorem Aankondiging.geenVerrassing (a : Aankondiging) (h : a.inOrde true = true) (hb : a.bedenkingenVerwacht = true) :
    a.zienswijzeMogelijk = true ∧ a.belanghebbendeIngelicht = true := by
  simp_all [Aankondiging.inOrde]

/-! ## De verplichte categorieën (art. 3.3) -/

/-- Een onderdeel van art. 3.3 lid 1 (a–e) of lid 2 (a–l). -/
@[artikel "3.3" 1, artikel "3.3" 2]
structure Onderdeel where
  lid : Nat
  letter : Char
  deriving DecidableEq, Repr

/-- De onderdelen van art. 3.3 lid 1 en 2. -/
@[artikel "3.3" 1, artikel "3.3" 2]
def art3_3_onderdelen : List Onderdeel :=
  "abcde".toList.map (⟨1, ·⟩) ++ "abcdefghijkl".toList.map (⟨2, ·⟩)

/-- Art. 3.3 lid 1 en 2 met art. 10.3 lid 2: welke onderdelen in werking zijn. Bij de andere staat: "dit onderdeel is nog niet in werking
getreden". -/
@[artikel "3.3" 1, artikel "3.3" 2, artikel "10.3" 2]
def Onderdeel.inWerking (o : Onderdeel) : Bool :=
  /- wetten; andere besluiten van algemene strekking; organisatie en werkwijze; bereikbaarheid; vergaderstukken van de Staten-Generaal -/
  [⟨1, 'a'⟩, ⟨1, 'b'⟩, ⟨1, 'd'⟩, ⟨1, 'e'⟩, ⟨2, 'b'⟩].contains o

/-- **Van de zeventien verplichte categorieën gelden er vijf.** Van de lijst in lid 2 is dat alleen onderdeel b, over de Staten-Generaal: voor
gemeenten en ministeries verplicht lid 2 nu tot niets. -/
theorem art3_3_vijfVanZeventien :
    art3_3_onderdelen.length = 17 ∧ (art3_3_onderdelen.filter (·.inWerking)).length = 5 ∧
      (art3_3_onderdelen.filter fun o => o.lid == 2 && o.inWerking) = [⟨2, 'b'⟩] := by decide

/-- Art. 3.3 lid 5 onder a tot en met g: de onderdelen waarvoor een afwijkende termijn geldt. Onder h en i gelden voor heel lid 2. -/
@[artikel "3.3" 5]
def art3_3_lid5_voor : List (Char × List Onderdeel) :=
  [('a', [⟨1, 'c'⟩, ⟨2, 'e'⟩]), ('b', [⟨2, 'e'⟩, ⟨2, 'j'⟩]), ('c', [⟨2, 'b'⟩, ⟨2, 'c'⟩]), ('d', [⟨2, 'd'⟩]), ('e', [⟨2, 'i'⟩]),
   ('f', [⟨2, 'j'⟩]), ('g', [⟨2, 'k'⟩])]

/-- **Zes van de zeven bijzondere termijnen gaan over iets dat nog niet geldt.** Alleen onder c, over vergaderstukken, heeft nu betekenis. -/
theorem art3_3_lid5_slapend : (art3_3_lid5_voor.filter fun x => x.2.any (·.inWerking)).map (·.1) = ['c'] := by decide

/-- Art. 3.3a: de onderdelen van art. 3.3 lid 2 waarvoor een overzicht in de plaats kan komen: beschikkingen (lid 1 en 2) en oordelen over klachten
(lid 3). -/
@[artikel "3.3a" 1, artikel "3.3a" 2, artikel "3.3a" 3]
def art3_3a_vervangt : List Onderdeel := [⟨2, 'k'⟩, ⟨2, 'l'⟩]

/-- **Heel art. 3.3a wacht op art. 3.3:** het biedt een alternatief voor plichten die nog niet bestaan. -/
theorem art3_3a_slapend : art3_3a_vervangt.all (!·.inWerking) = true := by decide

/-- Art. 3.3a lid 5: een overzicht wordt ten minste iedere twee weken bijgewerkt. -/
@[artikel "3.3a" 5]
def art3_3a_lid5_opTijd (vorige volgende : Dag) : Bool := decide (volgende ≤ vorige + weken 2)

/-- Via een overzicht duurt het niet langer dan met losse stukken: wat na de vorige bijwerking is vastgesteld, staat er binnen twee weken in. -/
theorem art3_3a_nietTrager (vorige volgende vastgesteld : Dag) (h : art3_3a_lid5_opTijd vorige volgende = true) (hv : vorige ≤ vastgesteld) :
    volgende ≤ vastgesteld + weken 2 :=
  Nat.le_trans (of_decide_eq_true h) (Nat.add_le_add_right hv _)

/-- Art. 3.3 lid 4 en lid 5 onder c: de laatste dag voor openbaarmaking; `none`: het onderdeel geldt niet. Vergaderstukken komen tegelijk met de
verspreiding onder de deelnemers, de rest binnen twee weken na vaststelling of ontvangst. -/
@[artikel "3.3" 4, artikel "3.3" 5]
def art3_3_uiterlijk (o : Onderdeel) (vastgesteldOfOntvangen verspreid : Dag) : Option Dag :=
  if !o.inWerking then none
  else if o == ⟨2, 'b'⟩ then some verspreid
  else AlgemeneTermijnenwet.einddag vastgesteldOfOntvangen (.weken 2)

/-- Een nieuwe verordening moet binnen twee weken online staan; een Kamerstuk krijgt iedereen op dezelfde dag als de Kamerleden. -/
theorem art3_3_uiterlijk_vergelijking (v d : Dag) :
    art3_3_uiterlijk ⟨1, 'a'⟩ v d = AlgemeneTermijnenwet.einddag v (.weken 2) ∧ art3_3_uiterlijk ⟨2, 'b'⟩ v d = some d ∧
      art3_3_uiterlijk ⟨2, 'k'⟩ v d = none := ⟨rfl, rfl, rfl⟩

/-- Art. 3.3 lid 2, aanhef: de uitzonderingen van art. 5.1 en 5.2 gelden bij lid 2. Lid 1 heeft dat voorbehoud niet. -/
@[artikel "3.3" 1, artikel "3.3" 2]
def art3_3_moet (o : Onderdeel) (p : Passage) : Bool := o.inWerking && (o.lid == 1 || p.moetOpenbaar)

/-- **Een wet of beleidsregel kan niet geheim zijn:** voor lid 1 geldt geen enkele uitzonderingsgrond. -/
theorem art3_3_lid1_zonderUitzondering (l : List Belang) :
    art3_3_moet ⟨1, 'a'⟩ { belangen := l } = true ∧ art3_3_moet ⟨1, 'b'⟩ { belangen := l } = true := ⟨rfl, rfl⟩

/-- Art. 3.3 lid 8: moet het bestuursorgaan melden dat van een stuk iets of alles niet openbaar wordt? -/
@[artikel "3.3" 8]
def art3_3_lid8_mededelingNodig (stuk : List Passage) : Bool := stuk.any (!·.moetOpenbaar)

/-- **Er wordt nooit stilzwijgend gelakt.** Zonder mededeling mag de lezer erop rekenen dat het stuk volledig is. -/
theorem art3_3_lid8_geenStilLakken (stuk : List Passage) (h : art3_3_lid8_mededelingNodig stuk = false) :
    ∀ p ∈ stuk, p.moetOpenbaar = true := by simpa [art3_3_lid8_mededelingNodig] using h

/-- Art. 3.3b: wat volgens art. 3.3 openbaar moet, gaat via de digitale infrastructuur van de minister. Andere stukken mogen daar ook. -/
@[artikel "3.3b"]
def art3_3b_viaInfrastructuur (o : Onderdeel) (p : Passage) : Bool := art3_3_moet o p

/-- Een besluit van algemene strekking staat daar altijd; een beschikking hoeft er nu nog niet te staan. -/
theorem art3_3b_beschikking (p : Passage) :
    art3_3b_viaInfrastructuur ⟨1, 'b'⟩ p = true ∧ art3_3b_viaInfrastructuur ⟨2, 'k'⟩ p = false := ⟨rfl, rfl⟩

/-! ## Inwerkingtreding en overgang (art. 10.2–10.3) -/

/-- Art. 10.3 lid 1: "met ingang van de eerste dag van de zevende kalendermaand na de datum van uitgifte van het Staatsblad". -/
@[artikel "10.3" 1]
def art10_3_inwerkingtreding (uitgifte : Datum) : Datum := ({ uitgifte with dag := 1 } : Datum).plusMaanden 7

/-- Het Staatsblad met de wet (2021, 499) verscheen op 27 oktober 2021. Zij geldt dus sinds 1 mei 2022, zoals het Basiswettenbestand vermeldt. -/
theorem art10_3_datum : art10_3_inwerkingtreding ⟨2021, 10, 27⟩ = ⟨2022, 5, 1⟩ := by decide

/-- Art. 8.9 lid 1: de evaluatie gaat binnen vijf jaar na de inwerkingtreding naar de Staten-Generaal. -/
@[artikel "8.9" 1]
def art8_9_evaluatieUiterlijk (uitgifte : Datum) : Datum := (art10_3_inwerkingtreding uitgifte).plusJaren 5

/-- De evaluatie moet er uiterlijk op 1 mei 2027 zijn; op de peildatum hoeft dat nog niet. -/
theorem art8_9_datum : art8_9_evaluatieUiterlijk ⟨2021, 10, 27⟩ = ⟨2027, 5, 1⟩ ∧
    peildatum.nr < (art8_9_evaluatieUiterlijk ⟨2021, 10, 27⟩).nr := by decide +kernel

/-- Art. 10.2a: art. 3.3 lid 1 en 2 geldt niet voor documenten van voor de dag waarop de plicht voor dit bestuursorgaan ging gelden. `plichtVanaf`:
die dag, als hij er is; art. 10.2 laat de minister per bestuursorgaan een andere kiezen. -/
@[artikel "10.2" 1, artikel "10.2" 2, artikel "10.2a"]
def art10_2a_plicht (plichtVanaf : Option Dag) (vastgesteldOfOntvangen : Dag) : Bool :=
  plichtVanaf.any fun d => decide (d ≤ vastgesteldOfOntvangen)

/-- **Oude stukken komen niet vanzelf online, maar kunnen wel worden opgevraagd.** -/
theorem art10_2a_oudeStukken (d v : Dag) (h : v < d) :
    art10_2a_plicht (some d) v = false ∧ ({} : Passage).moetOpenbaar = true := by
  refine ⟨?_, by decide⟩
  have : ¬ d ≤ v := Nat.not_le.2 h
  simp [art10_2a_plicht, this]

/-- Art. 10.2b lid 1: zolang art. 3.3 lid 2 onder e niet geldt, maakt de Afdeling advisering van de Raad van State haar adviezen zelf openbaar. -/
@[artikel "10.2b" 1]
def art10_2b_raadMaaktOpenbaar : Bool := !Onderdeel.inWerking ⟨2, 'e'⟩

vereist WetOpDeRaadVanState art "21" voor art10_2b_raadMaaktOpenbaar omdat "lid 1 onder b: adviezen op verzoek"
vereist WetOpDeRaadVanState art "21a" voor art10_2b_raadMaaktOpenbaar omdat "lid 1 onder c: voorlichting"

end Wetgeving.WetOpenOverheid
