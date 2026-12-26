import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Bestuursorgaan

/-!
# Wet open overheid, art. 1.1, 2.1, 2.2, 2.4 en 2.5: voor wie en waarvoor de wet geldt

Bron: BWBR0045754, toestand 2026-08-15.
<https://wetten.overheid.nl/BWBR0045754/2026-08-15>
-/

namespace Wetgeving.WetOpenOverheid

/-! ## Welke organen (art. 2.2) -/

/-- In welke rol de Raad van State handelt (art. 2.2 lid 1 onder d). Voor andere organen maakt de rol niets uit. -/
@[artikel "2.2" 1]
inductive Rol where
  | gewoon
  /-- "tenzij de Raad het koninklijk gezag uitoefent" -/
  | koninklijkGezag
  /-- "met uitzondering van de Afdeling bestuursrechtspraak" -/
  | bestuursrechtspraak
  deriving DecidableEq, Repr

/-- Art. 2.2 lid 1 onder b tot en met f: de organen die de wet naast de bestuursorganen noemt. -/
@[artikel "2.2" 1]
def art2_2_lid1_genoemd (r : Rol) : Awb.Art1_1_Instantie → Bool
  | .staatsorgaan .statenGeneraal | .staatsorgaan .raadVoorDeRechtspraak | .staatsorgaan .collegeVanAfgevaardigden
  | .staatsorgaan .algemeneRekenkamer | .staatsorgaan .ombudsman => true
  | .staatsorgaan .raadVanState => r == .gewoon
  | _ => false

vereist WetNationaleOmbudsman art "9" lid 1 voor art2_2_lid1_genoemd omdat "lid 1 onder f: de substituut-ombudsmannen"

/-- Art. 2.2 lid 1 en 2: geldt de wet voor deze instantie? Wat onder b tot en met f staat, wordt met een bestuursorgaan gelijkgesteld. -/
@[artikel "2.2" 1, artikel "2.2" 2]
def art2_2_vanToepassing (orgaanPubliekrechtelijk openbaarGezag : Bool) (i : Awb.Art1_1_Instantie) (r : Rol := .gewoon) : Bool :=
  Awb.art1_1_bestuursorgaan orgaanPubliekrechtelijk openbaarGezag i || art2_2_lid1_genoemd r i

/-- Een gewoon bestuursorgaan valt er altijd onder. -/
theorem art2_2_bestuursorgaan (p g : Bool) (i : Awb.Art1_1_Instantie) (r : Rol) (h : Awb.art1_1_bestuursorgaan p g i = true) :
    art2_2_vanToepassing p g i r = true := by simp [art2_2_vanToepassing, h]

/-- **De Woo haalt zes van de tien organen terug die de Awb uitzondert.** De wetgever, de rechter en de twee commissies voor de
inlichtingendiensten blijven erbuiten. -/
theorem art2_2_ruimerDanAwb (o : Awb.Art1_1_Staatsorgaan) :
    Awb.art1_1_bestuursorgaan true true (.staatsorgaan o) = false ∧
      (art2_2_vanToepassing true true (.staatsorgaan o) = false ↔
        o ∈ [.wetgevendeMacht, .rechtspraak, .commissieVanToezichtInlichtingendiensten, .toetsingscommissieInzetBevoegdheden]) := by
  cases o <;> decide

/-- **De Raad van State valt eronder als adviseur, niet als rechter of als waarnemer van het koninklijk gezag.** -/
theorem art2_2_raadVanState (r : Rol) :
    art2_2_vanToepassing true true (.staatsorgaan .raadVanState) r = true ↔ r = .gewoon := by cases r <;> decide

/-- Lid 1 noemt de organen, maar niet hun voorzitters, leden, griffiers en commissies, die art. 1:1 lid 2 onder g Awb wel uitzondert.
Naar de letter geldt de wet voor de Tweede Kamer, maar niet voor haar voorzitter als eigen orgaan. -/
theorem art2_2_functionarissen (o : Awb.Art1_1_Staatsorgaan) (r : Rol) (h : Awb.art1_1_lid2_uitgezonderd (.functionaris o) = true) :
    art2_2_vanToepassing true true (.functionaris o) r = false := by
  cases o <;> cases r <;> revert h <;> decide

/-! ## Publieke informatie (art. 1.1 en 2.1) -/

/-- Een stuk bij een orgaan waarvoor de wet geldt (art. 2.1). -/
@[artikel "2.1"]
structure Stukgegevens where
  /-- "schriftelijk stuk of ander geheel van vastgelegde gegevens" -/
  vastgelegd : Bool
  /-- "opgemaakt of ontvangen" door zo'n orgaan. -/
  opgemaaktOfOntvangen : Bool
  /-- "naar zijn aard verband houdt met de publieke taak" -/
  verbandMetPubliekeTaak : Bool
  /-- Het stuk berust bij het orgaan. -/
  berust : Bool
  deriving DecidableEq, Repr

/-- Art. 2.1: het stuk is een document. -/
@[artikel "2.1"]
def Stukgegevens.document (s : Stukgegevens) : Bool := s.vastgelegd && s.opgemaaktOfOntvangen && s.verbandMetPubliekeTaak

/-- Art. 2.1: publieke informatie is wat in documenten staat die bij het orgaan berusten. -/
@[artikel "2.1"]
def Stukgegevens.publiekeInformatie (s : Stukgegevens) : Bool := s.document && s.berust

vereist WetMilieubeheer art "19.1a" voor Stukgegevens omdat "wat milieu-informatie is"

/-- Art. 1.1: "Eenieder heeft recht op toegang tot publieke informatie zonder daartoe een belang te hoeven stellen, behoudens bij deze wet
gestelde beperkingen." -/
@[artikel "1.1"]
def art1_1_recht (s : Stukgegevens) (_belangGesteld beperkt : Bool) : Bool := s.publiekeInformatie && !beperkt

/-- **Waarom je het wilt weten, doet er niet toe.** -/
theorem art1_1_zonderBelang (s : Stukgegevens) (b : Bool) : art1_1_recht s false b = art1_1_recht s true b := rfl

/-- Wat nergens is vastgelegd, hoeft niet op verzoek te worden opgeschreven: het recht gaat over bestaande documenten. -/
theorem art1_1_alleenVastgelegd (s : Stukgegevens) (belang b : Bool) (h : art1_1_recht s belang b = true) :
    s.vastgelegd = true ∧ s.berust = true := by
  simp_all [art1_1_recht, Stukgegevens.publiekeInformatie, Stukgegevens.document]

/-! ## Hoe de informatie wordt gegeven (art. 2.4) -/

/-- De vormen van art. 2.4 lid 3, van meest naar minst bruikbaar. -/
@[artikel "2.4" 3]
inductive Vorm where
  /-- a: geschikt voor hergebruik. -/
  | hergebruik
  /-- b: anders elektronisch doorzoekbaar. -/
  | doorzoekbaar
  /-- c: een kopie van de letterlijke inhoud. -/
  | kopie
  /-- d: uittreksel, samenvatting, inlichtingen of terinzagelegging. -/
  | uittrekselOfInzage
  deriving DecidableEq, Repr

/-- Wat redelijkerwijs van het bestuursorgaan is te vergen (art. 2.4 lid 3). -/
@[artikel "2.4" 3]
structure Vergbaar where
  openFormaat : Bool
  elektronisch : Bool
  kopie : Bool
  deriving DecidableEq, Repr

/-- Art. 2.4 lid 3: een volgende vorm komt pas in beeld als de vorige niet kan worden gevergd. -/
@[artikel "2.4" 3]
def art2_4_lid3_vorm (v : Vergbaar) : Vorm :=
  if v.openFormaat then .hergebruik else if v.elektronisch then .doorzoekbaar else if v.kopie then .kopie else .uittrekselOfInzage

/-- Een samenvatting volstaat alleen als het bestuursorgaan niets beters kan geven. -/
theorem art2_4_samenvattingLaatste (v : Vergbaar) :
    art2_4_lid3_vorm v = .uittrekselOfInzage ↔ v.openFormaat = false ∧ v.elektronisch = false ∧ v.kopie = false := by
  obtain ⟨a, b, c⟩ := v; cases a <;> cases b <;> cases c <;> decide

/-- Art. 4.5 lid 1: de verzoeker krijgt de vorm die hij vraagt; kan die niet worden gevergd, dan de vorm van art. 2.4 lid 3. -/
@[artikel "4.5" 1]
def art4_5_lid1_vorm (gevraagd : Vorm) (gevraagdeTeVergen : Bool) (v : Vergbaar) : Vorm :=
  if gevraagdeTeVergen then gevraagd else art2_4_lid3_vorm v

/-- Art. 4.5 lid 1 en 2: wat de verzoeker krijgt. `none`: een verwijzing, omdat de informatie al voor het publiek beschikbaar is in een vorm die voor
hem gemakkelijk toegankelijk is. -/
@[artikel "4.5" 1, artikel "4.5" 2]
def art4_5_antwoord (alGemakkelijkToegankelijk : Bool) (gevraagd : Vorm) (gevraagdeTeVergen : Bool) (v : Vergbaar) : Option Vorm :=
  if alGemakkelijkToegankelijk then none else some (art4_5_lid1_vorm gevraagd gevraagdeTeVergen v)

/-- **Alleen een verwijzing krijgt wie de informatie zelf gemakkelijk kan vinden.** Dat zij ergens openbaar is, volstaat niet. -/
theorem art4_5_alleenVerwijzing (t : Bool) (g : Vorm) (tv : Bool) (v : Vergbaar) : art4_5_antwoord t g tv v = none ↔ t = true := by
  cases t <;> simp [art4_5_antwoord]

/-- **Wie een kopie vraagt, kan niet met een samenvatting worden afgescheept zolang een kopie te vergen is.** -/
theorem art4_5_geenSamenvatting (t : Bool) (v : Vergbaar) (h : v.kopie = true) :
    art4_5_lid1_vorm .kopie t v ≠ .uittrekselOfInzage := by
  obtain ⟨a, b, c⟩ := v; cases h; cases t <;> cases a <;> cases b <;> decide

end Wetgeving.WetOpenOverheid
