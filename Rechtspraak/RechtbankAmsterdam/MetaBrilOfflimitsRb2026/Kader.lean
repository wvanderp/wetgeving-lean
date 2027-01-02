import Basis.Motivering
import Wetgeving.Europa.AVG.H02.Rechtmatigheid
import Wetgeving.Europa.AVG.H04.Ontwerp
import Wetgeving.Europa.AVG.H08.Rechtsmiddelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.CollectieveActie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaad
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.KortGeding

/-!
# Het juridische kader: de slimme bril verkopen, en beelden ervan verwerken

Twee vragen, met elk een eigen keten: handelt de aanbieder onrechtmatig door de bril zo op de markt te brengen (art. 6:162 BW), en verwerkt Meta de beelden in strijd met de AVG? Het andere
vonnis van dezelfde dag gebruikt de tweede keten ook.
-/

namespace Rechtspraak.MetaBrilOfflimitsRb2026

open Wetgeving

/-! ## De bril aanbieden -/

/-- De oordelen waarvan het verbod om de bril aan te bieden afhangt. -/
structure Oordelen where
  /-- Art. 254 lid 1 Rv. -/
  spoedeisend : Bool
  /-- De aanbieder maakt zelf inbreuk op de persoonlijke levenssfeer van anderen. -/
  eigenInbreuk : Bool
  /-- Het is te voorzien dat gebruikers op grote schaal in de levenssfeer van anderen binnendringen. -/
  inmengingVoorzienbaar : Bool
  /-- De bril heeft effectieve waarborgen daartegen, technisch of anders. -/
  effectieveWaarborgen : Bool
  /-- De inmenging hangt samen met ontwerp en functies die de aanbieder koos; hij is niet neutraal. -/
  gevolgVanOntwerp : Bool
  /-- Een zwaarwegend legitiem doel rechtvaardigt het aanbieden aan iedereen. -/
  rechtvaardiging : Bool
  deriving DecidableEq, Repr

/-- Rov. 4.26, 4.27, 4.39, 4.41 en 4.42: het aanbieden als gedraging. De uitleg van de zorgvuldigheidsnorm is van de rechter: wie een product ontwerpt waarvan grootschalige inbreuken zijn te voorzien, moet
voor effectieve waarborgen zorgen. -/
@[overweging "4.26", overweging "4.27", overweging "4.39", overweging "4.41", overweging "4.42"]
def aanbieden (o : Oordelen) : BurgerlijkWetboek.Gedraging where
  inbreukOpRecht := o.eigenInbreuk
  strijdMetOngeschrevenRecht := o.inmengingVoorzienbaar && o.gevolgVanOntwerp && !o.effectieveWaarborgen
  rechtvaardigingsgrond := o.rechtvaardiging

/-- Vordering I: de rechter verbiedt het aanbieden. `ontvankelijk`: art. 3:305a BW. -/
@[overweging "4.1", overweging "4.23", overweging "4.44"]
def aanbiedverbod (ontvankelijk : Bool) (o : Oordelen) : Bool :=
  WetboekVanBurgerlijkeRechtsvordering.art254_lid1_bevoegd o.spoedeisend && BurgerlijkWetboek.art3_296_lid1_veroordeling
    { verplicht := BurgerlijkWetboek.art6_162_lid2_onrechtmatig (aanbieden o), gevorderdDoorGerechtigde := ontvankelijk, voldoendeBelang := o.spoedeisend }

/-- Wat het vonnis over elk punt vaststelt; `none`: niets. -/
structure Vaststellingen where
  spoedeisend : Vaststelling := none
  eigenInbreuk : Vaststelling := none
  inmengingVoorzienbaar : Vaststelling := none
  effectieveWaarborgen : Vaststelling := none
  gevolgVanOntwerp : Vaststelling := none
  rechtvaardiging : Vaststelling := none

/-- Alle volledige oordelen die passen bij wat is vastgesteld. -/
def Vaststellingen.aanvullingen (v : Vaststellingen) : List Oordelen :=
  v.spoedeisend.opties.flatMap fun spoedeisend => v.eigenInbreuk.opties.flatMap fun eigenInbreuk =>
  v.inmengingVoorzienbaar.opties.flatMap fun inmengingVoorzienbaar => v.effectieveWaarborgen.opties.flatMap fun effectieveWaarborgen =>
  v.gevolgVanOntwerp.opties.flatMap fun gevolgVanOntwerp => v.rechtvaardiging.opties.map fun rechtvaardiging =>
    { spoedeisend, eigenInbreuk, inmengingVoorzienbaar, effectieveWaarborgen, gevolgVanOntwerp, rechtvaardiging }

/-- **Wanneer de bril van de markt moet**, als de zaak spoed heeft en de aanbieder niet zelf filmt: precies als de inbreuken zijn te voorzien, uit het ontwerp komen, niet door waarborgen worden voorkomen en niet
gerechtvaardigd zijn. Een lampje dat echt werkt, had de uitkomst kunnen veranderen. -/
theorem aanbiedverbod_iff (o : Oordelen) (hs : o.spoedeisend = true) (he : o.eigenInbreuk = false) :
    aanbiedverbod true o = true ↔ o.inmengingVoorzienbaar = true ∧ o.gevolgVanOntwerp = true ∧ o.effectieveWaarborgen = false ∧ o.rechtvaardiging = false := by
  obtain ⟨s, e, i, w, g, r⟩ := o
  cases hs; cases he
  cases i <;> cases w <;> cases g <;> cases r <;> decide

/-! ## De beelden verwerken -/

/-- De vier verwerkingen die het vonnis onderscheidt (rov. 4.51). -/
@[overweging "4.51"]
inductive Proces where
  /-- i: de gebruiker maakt een opname en bewaart haar. -/
  | opnemen
  /-- ii: de gebruiker zet haar op Facebook of Instagram. -/
  | uploaden
  /-- iii: wat Meta daarna met de beelden doet, ook het trainen van AI. -/
  | naUpload
  /-- iv: beelden die naar Meta gaan om een vraag aan de AI-assistent te beantwoorden. -/
  | aiAssistent
  deriving DecidableEq, Repr

/-- Wie doel en middelen bepaalt. -/
inductive Bepaler where
  | gebruiker | metaIerland
  deriving DecidableEq, Repr

/-- Rov. 4.55–4.60: tot en met het uploaden bepaalt de gebruiker het doel en de middelen, daarna Meta Ierland. -/
@[overweging "4.55", overweging "4.56", overweging "4.57", overweging "4.58", overweging "4.60"]
def Proces.bepaler : Proces → Bepaler
  | .opnemen | .uploaden => .gebruiker
  | .naUpload | .aiAssistent => .metaIerland

/-- Rov. 4.53 en 4.61: is deze partij verwerkingsverantwoordelijke (art. 4 onder 7 AVG)? -/
@[overweging "4.53", overweging "4.61"]
def verantwoordelijk (b : Bepaler) (p : Proces) : Bool := AVG.art4_verantwoordelijk (p.bepaler == b) (p.bepaler == b)

/-- Rov. 4.69 en 4.70: mag de rechter Meta Ierland deze verwerking verbieden? Zij moet er verantwoordelijk voor zijn, en niet hebben aangetoond dat zij de beginselen van art. 5 AVG naleeft. -/
@[overweging "4.62", overweging "4.69", overweging "4.70"]
def verwerkingsverbod (ontvankelijk spoedeisend : Bool) (b : AVG.Beginselen) (p : Proces) : Bool :=
  WetboekVanBurgerlijkeRechtsvordering.art254_lid1_bevoegd spoedeisend && BurgerlijkWetboek.art3_296_lid1_veroordeling
    { verplicht := verantwoordelijk .metaIerland p && !b.aangetoond, gevorderdDoorGerechtigde := ontvankelijk, voldoendeBelang := spoedeisend }

/-- **Zwijgen over de grondslag is genoeg voor een verbod**, wat Meta verder ook had uitgelegd. Zij moet het aantonen, niet de eiser. -/
theorem zwijgen_isGenoeg (b : AVG.Beginselen) (h : b.rechtmatig = none) : verwerkingsverbod true true b .naUpload = true ∧ verwerkingsverbod true true b .aiAssistent = true := by
  have := AVG.art5_zwijgen b (.inl h)
  constructor <;> simp [verwerkingsverbod, verantwoordelijk, AVG.art4_verantwoordelijk, Proces.bepaler, this, WetboekVanBurgerlijkeRechtsvordering.art254_lid1_bevoegd,
    BurgerlijkWetboek.art3_296_lid1_veroordeling, BurgerlijkWetboek.Nakomingsvordering.toewijsbaar, BurgerlijkWetboek.art3_303_komtToe]

/-- Rov. 5.4 (en 5.1 in het andere vonnis): het verbod geldt "zolang daarvoor geen geldige rechtsgrondslag als bedoeld in artikel 6 AVG of artikel 9 AVG is". -/
@[overweging "5.4"]
def dictumVerbiedt (grondslag : Option AVG.Grondslag) (bijzonder uitzonderingArt9 : Bool) : Bool := !AVG.rechtmatig grondslag bijzonder uitzonderingArt9

/-- **Het verbod is smaller dan het verwijt.** Krijgt Meta een grondslag, dan houdt het verbod op, ook als zij nog steeds niet uitlegt waarvoor zij de beelden gebruikt. Dat blijft in strijd met de AVG, maar kost dan geen
dwangsom. -/
theorem dictum_smaller : dictumVerbiedt (some (.toestemming {})) false false = false ∧ dictumVerbiedt none false false = true ∧
    ({ rechtmatig := some true } : AVG.Beginselen).aangetoond = false := by decide

end Rechtspraak.MetaBrilOfflimitsRb2026
