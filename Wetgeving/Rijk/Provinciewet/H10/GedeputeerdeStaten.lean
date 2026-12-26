import Wetgeving.Rijk.Gemeentewet.H10.Uitoefening
import Wetgeving.Rijk.Provinciewet.H03.Gedeputeerden
import Wetgeving.Rijk.Provinciewet.H05.Commissies

/-!
# Provinciewet, hoofdstuk X: de bevoegdheid van gedeputeerde staten (art. 158–167 en 174)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De behandeling van administratieve geschillen (art. 168–172) staat in `H10/Geschillen.lean`; art. 163 lid 2 en 165 staan naast art. 107 in `H08/AlgemeneBepalingen.lean`. Art. 157, 159–162, 164 en 173 zijn vervallen.
-/

namespace Wetgeving.Provinciewet

/-! ## Art. 158: bevoegdheden -/

/-- De onderdelen van art. 158 lid 1. Onder f staat hier het toezicht op waterstaatswerken; de civiele verdediging staat onder g, en jaarmarkten ontbreken. -/
@[artikel "158" 1]
inductive Art158_Onderdeel where
  /-- a: het dagelijks bestuur. -/
  | dagelijksBestuur
  /-- b: beslissingen van provinciale staten voorbereiden en uitvoeren. -/
  | voorbereidenEnUitvoeren
  /-- c: regels over de ambtelijke organisatie, behalve de griffie. -/
  | organisatie
  /-- d: privaatrechtelijke rechtshandelingen. -/
  | privaatrecht
  /-- e: rechtsgedingen, bezwaar- en beroepsprocedures. -/
  | procederen
  /-- f: toezicht op waterstaatswerken. -/
  | waterstaatswerken
  /-- g: voorbereiding van de civiele verdediging. -/
  | civieleVerdediging
  deriving DecidableEq, Repr

/-- De letter van een onderdeel. -/
@[artikel "158" 1]
def Art158_Onderdeel.letter : Art158_Onderdeel → Char
  | .dagelijksBestuur => 'a'
  | .voorbereidenEnUitvoeren => 'b'
  | .organisatie => 'c'
  | .privaatrecht => 'd'
  | .procederen => 'e'
  | .waterstaatswerken => 'f'
  | .civieleVerdediging => 'g'

/-- Art. 158 lid 1 onder a en b: wie bestuurt en uitvoert: gedeputeerde staten, tenzij de wet een ander orgaan ermee belast. Het uitvoeren kan alleen de commissaris overnemen. -/
@[artikel "158" 1]
def art158_uitvoerder (wetBelast : Option Orgaan) : Orgaan := wetBelast.getD .gedeputeerdeStaten

/-- Art. 158 lid 1 onder e: gedeputeerde staten besluiten te procederen, ook namens provinciale staten; in zaken die hen aangaan, kunnen provinciale staten anders beslissen. -/
@[artikel "158" 1]
def art158_lid1_e_magProcederen (gaatStatenAan statenBeslissenAnders : Bool) : Bool := !gaatStatenAan || !statenBeslissenAnders

/-- Art. 158 lid 1 onder f: houden gedeputeerde staten toezicht op dit waterstaatswerk? Niet als de wet dat aan anderen opdraagt of het Rijk het werk beheert. -/
@[artikel "158" 1]
def art158_lid1_f_toezicht (isWaterstaatswerk bijWetAanAnderen beheerBijRijk : Bool) : Bool := isWaterstaatswerk && !bijWetAanAnderen && !beheerBijRijk

/-- **De provincie ziet toe op elke dijk en vaart waar niemand anders dat doet.** Rijkswater en werken met een eigen toezichthouder vallen af. -/
theorem art158_lid1_f_restbevoegdheid (w a r : Bool) (o : Orgaan) : (art158_lid1_f_toezicht w a r = true ↔ w = true ∧ a = false ∧ r = false) ∧ art158_uitvoerder none = .gedeputeerdeStaten ∧ art158_uitvoerder (some o) = o := by
  cases w <;> cases a <;> cases r <;> simp [art158_lid1_f_toezicht, art158_uitvoerder]

/-- Art. 158 lid 2, 163 lid 3 en 167 lid 4: provinciale staten kregen een ontwerp en konden hun wensen en bedenkingen geven. -/
@[artikel "158" 2, artikel "163" 3]
def statenVoorgehangen (ontwerpToegezonden gelegenheidWensenEnBedenkingen : Bool) : Bool := ontwerpToegezonden && gelegenheidWensenEnBedenkingen

/-- Art. 158 lid 2: mogen gedeputeerde staten een stichting, vennootschap, vereniging of ander privaatrechtelijk lichaam oprichten of erin deelnemen? Als het openbaar belang dat bijzonder aanwijst, en na voorhang. -/
@[artikel "158" 2]
def art158_lid2_magDeelnemen (bijzonderAangewezen ontwerpToegezonden gelegenheidStaten : Bool) : Bool := statenVoorgehangen ontwerpToegezonden gelegenheidStaten && bijzonderAangewezen

/-- Art. 158 lid 3: conservatoire maatregelen en het voorkomen van verjaring of verlies van recht gebeuren ook voordat over een rechtsgeding is besloten. -/
@[artikel "158" 3]
def art158_lid3_zonderProcesbesluit : Gemeentewet.Bewaring → Bool
  | .conservatoir | .voorkomenVerlies => true

/-! ## Art. 163 en 166: overdracht en machtiging -/

/-- Art. 163 lid 1 en 3: mogen gedeputeerde staten overdragen? Alleen aan een eigen bestuurscommissie, als de aard zich niet verzet, en na voorhang bij provinciale staten. -/
@[artikel "163" 1, artikel "163" 3]
def art163_magOverdragen (o : Gemeentewet.Overdracht) : Bool := !o.aardVerzetZich && o.eigenCommissie && o.voorgehangen

/-- Art. 166 lid 1: kunnen deze leden van gedeputeerde staten worden gemachtigd? Een of meer eigen leden, ook de commissaris, tenzij de regeling zich verzet. -/
@[artikel "166" 1]
def art166_lid1_magMachtigen {P : Type} [DecidableEq P] (c : College P) (gemachtigden : List P) (regelingVerzetZich : Bool) : Bool :=
  !gemachtigden.isEmpty && gemachtigden.all c.leden.contains && !regelingVerzetZich

/-- Art. 166 lid 2 en 3: wie verantwoordelijk is voor wat een gemachtigd lid doet, en hem aanwijzingen kan geven: gedeputeerde staten. -/
@[artikel "166" 2, artikel "166" 3]
def art166_verantwoordelijk (_gemachtigdLid : Bool) : Orgaan := .gedeputeerdeStaten

/-- Eén gedeputeerde kan worden gemachtigd, een buitenstaander niet, en de verantwoordelijkheid blijft bij het college. -/
theorem art166_machtiging (v m : Bool) : let c : College Nat := ⟨0, [1, 2, 3]⟩
    art166_lid1_magMachtigen c [1] v = !v ∧ art166_lid1_magMachtigen c [0, 2] v = !v ∧ art166_lid1_magMachtigen c [1, 9] false = false ∧ art166_lid1_magMachtigen c [] false = false ∧
    art166_verantwoordelijk m = .gedeputeerdeStaten := by cases v <;> exact ⟨by decide, by decide, by decide, by decide, rfl⟩

/-! ## Art. 167: verantwoording aan provinciale staten -/

/-- Art. 167 lid 2 en 3 en 179 lid 2 en 3: moeten de inlichtingen worden gegeven? Wat provinciale staten voor hun taak nodig hebben altijd; op vragen van leden niet bij strijd met het openbaar belang. -/
@[artikel "167" 2, artikel "167" 3, artikel "179" 2, artikel "179" 3]
def moetVerstrekken (strijdMetOpenbaarBelang : Bool) (v : Gemeentewet.Inlichtingenvraag) : Bool := v == .nodigVoorTaakRaad || !strijdMetOpenbaarBelang

/-- Art. 167 lid 1 en 179 lid 1: wie over welk bestuur verantwoording schuldig is: gedeputeerde staten als geheel en elk lid afzonderlijk; over het bestuur van de commissaris alleen hij. -/
@[artikel "167" 1, artikel "179" 1]
def verantwoordingSchuldig {P : Type} [DecidableEq P] (c : College P) (overBestuurVanCommissaris : Bool) (p : P) : Bool := if overBestuurVanCommissaris then p == c.commissaris else c.leden.contains p

/-- Het gebruik van een bevoegdheid waarover provinciale staten vooraf moeten horen (art. 167 lid 4 en 5). -/
@[artikel "167" 4, artikel "167" 5]
structure Voorgenomen where
  bevoegdheid : Art158_Onderdeel
  /-- Provinciale staten vragen erom. -/
  statenVragen : Bool
  /-- De uitoefening kan ingrijpende gevolgen hebben voor de provincie. -/
  ingrijpend : Bool
  /-- Lid 5: de uitoefening kan geen uitstel lijden. -/
  geenUitstel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 167 lid 4 en 5: moeten provinciale staten vooraf worden ingelicht? Bij onderdeel d, e en g, als zij het vragen of de gevolgen ingrijpend zijn. Bij procederen (e) mag het bij spoed achteraf. -/
@[artikel "167" 4, artikel "167" 5]
def Voorgenomen.vooraf (v : Voorgenomen) : Bool := ['d', 'e', 'g'].contains v.bevoegdheid.letter && (v.statenVragen || v.ingrijpend) && !(v.bevoegdheid.letter == 'e' && v.geenUitstel)

/-- Art. 167 lid 4, tweede zin: bij ingrijpende gevolgen wachten gedeputeerde staten ook op de wensen en bedenkingen. -/
@[artikel "167" 4]
def Voorgenomen.magBesluiten (v : Voorgenomen) (ingelicht wensenOntvangen : Bool) : Bool := !v.vooraf || (ingelicht && (wensenOntvangen || !v.ingrijpend))

/-- **Over het toezicht op waterstaatswerken hoeven gedeputeerde staten niets vooraf te melden**, hoe ingrijpend ook. In de Gemeentewet valt elk onderdeel vanaf d onder de regel. -/
theorem voorgenomen_onderdelen (v i : Bool) : ([.dagelijksBestuur, .voorbereidenEnUitvoeren, .organisatie, .privaatrecht, .procederen, .waterstaatswerken, .civieleVerdediging] : List Art158_Onderdeel).map
      (fun o => (Voorgenomen.mk o true true false).vooraf) = [false, false, false, true, true, false, true] ∧
    (Voorgenomen.mk .privaatrecht v i false).vooraf = (v || i) ∧ (Voorgenomen.mk .privaatrecht true true true).vooraf = true ∧ (Voorgenomen.mk .procederen true true true).vooraf = false ∧
    (Voorgenomen.mk .civieleVerdediging true true true).vooraf = true := by cases v <;> cases i <;> decide

/-- Bij een ingrijpende aankoop moeten provinciale staten zijn ingelicht en hun wensen hebben gegeven; vroegen zij er alleen om, dan is inlichten genoeg. -/
theorem voorgenomen_besluiten (n w : Bool) : (Voorgenomen.mk .privaatrecht false true false).magBesluiten n w = (n && w) ∧ (Voorgenomen.mk .privaatrecht true false false).magBesluiten n w = n ∧
    (Voorgenomen.mk .privaatrecht false false false).magBesluiten n w = true ∧ (Voorgenomen.mk .procederen false true true).magBesluiten n w = true := by cases n <;> cases w <;> decide

/-! ## Art. 174: bemiddelen -/

/-- Een partij bij een geschil in de provincie (art. 174). -/
@[artikel "174"]
inductive Geschilpartij where
  | gemeente | waterschap
  /-- Een lichaam ingesteld bij gemeenschappelijke regeling. -/
  | samenwerkingsverband
  /-- Bijvoorbeeld een bedrijf of een inwoner. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 174: proberen gedeputeerde staten het geschil in der minne te laten bijleggen? Als beide partijen genoemd zijn en in hun provincie zijn gevestigd. Beslissen doen zij hier niet. -/
@[artikel "174"]
def art174_bemiddelen (a b : Geschilpartij) (beideInProvincie : Bool) : Bool := a != .ander && b != .ander && beideInProvincie

/-- Een ruzie tussen twee gemeenten hoort hier, een ruzie tussen een gemeente en een bedrijf niet, en over de provinciegrens ook niet. -/
theorem art174_wie (a b : Geschilpartij) (i : Bool) : art174_bemiddelen .gemeente .waterschap i = i ∧ art174_bemiddelen .samenwerkingsverband .gemeente i = i ∧ art174_bemiddelen .ander b i = false ∧ art174_bemiddelen a .ander i = false := by
  cases i <;> cases a <;> cases b <;> decide

end Wetgeving.Provinciewet
