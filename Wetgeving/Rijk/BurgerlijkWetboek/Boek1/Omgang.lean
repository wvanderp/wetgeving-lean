import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Kinderbescherming

/-!
# Burgerlijk Wetboek Boek 1, titel 15: omgang en informatie (art. 1:377a–1:377g)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wie omgang met een kind wil. -/
@[artikel "1:377a" 1]
inductive Omgangspartij where
  | ouderMetGezag
  | ouderZonderGezag
  /-- Bijvoorbeeld een grootouder, pleegouder of donor. -/
  | ander (nauwePersoonlijkeBetrekking : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:377a lid 1: het kind heeft recht op omgang met beide ouders en met wie een nauwe persoonlijke betrekking met hem heeft. -/
@[artikel "1:377a" 1]
def Omgangspartij.rechtVanKind : Omgangspartij → Bool
  | .ouderMetGezag | .ouderZonderGezag => true
  | .ander nauw => nauw

/-- Art. 1:377a lid 1, tweede zin: alleen de ouder zonder gezag heeft zelf een recht op omgang én een plicht daartoe. -/
@[artikel "1:377a" 1]
def Omgangspartij.eigenRechtEnPlicht : Omgangspartij → Bool
  | .ouderZonderGezag => true
  | _ => false

/-- Lid 2: wie de rechter om een regeling of ontzegging kan vragen. Het kind staat er niet bij; het kan alleen langs art. 1:377g. -/
@[artikel "1:377a" 2]
def Omgangspartij.kanVerzoeken : Omgangspartij → Bool := Omgangspartij.rechtVanKind

/-- Art. 1:377a lid 3: de gronden voor ontzegging. -/
@[artikel "1:377a" 3]
structure Ontzeggingsfeiten where
  ernstigNadeel : Bool := false
  ongeschiktOfNietInStaat : Bool := false
  leeftijdKind : Nat
  ernstigeBezwarenKind : Bool := false
  strijdMetZwaarwegendeBelangen : Bool := false
  deriving DecidableEq, Repr

@[artikel "1:377a" 3]
def Ontzeggingsfeiten.ontzeggen (f : Ontzeggingsfeiten) : Bool :=
  f.ernstigNadeel || f.ongeschiktOfNietInStaat || (decide (12 ≤ f.leeftijdKind) && f.ernstigeBezwarenKind) || f.strijdMetZwaarwegendeBelangen

/-- **Vanaf twaalf jaar kan een kind de omgang met ernstige bezwaren zelf tegenhouden**; daaronder tellen die bezwaren alleen via een van de andere gronden. -/
theorem art1_377a_twaalf : (⟨false, false, 12, true, false⟩ : Ontzeggingsfeiten).ontzeggen = true ∧ (⟨false, false, 11, true, false⟩ : Ontzeggingsfeiten).ontzeggen = false := by decide

/-- Art. 1:377b: de ouder met gezag houdt de ouder zonder gezag op de hoogte van gewichtige zaken en raadpleegt hem, tenzij de rechter dat voor het kind buiten toepassing laat. Wijzigen kan als bij omgang (lid 3). -/
@[artikel "1:377b" 1, artikel "1:377b" 2, artikel "1:377b" 3]
def art1_377b_informeren (gewichtig rechterSluitUit : Bool) : Bool := gewichtig && !rechterSluitUit

/-- Een verzoek van een ouder zonder gezag om informatie aan een school, arts of andere beroepskracht. -/
@[artikel "1:377c" 1]
structure Informatieverzoek where
  gevraagd : Bool := true
  beroepshalve : Bool := true
  belangrijk : Bool := true
  /-- De derde zou deze informatie ook aan de ouder met gezag, of bij wie het kind woont, geven. -/
  ookAanGezagsouder : Bool
  belangKindVerzet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:377c lid 1: de derde moet de informatie geven, tenzij hij haar ook de andere ouder niet zou geven of het belang van het kind zich verzet. -/
@[artikel "1:377c" 1]
def Informatieverzoek.moetGeven (i : Informatieverzoek) : Bool := i.gevraagd && i.beroepshalve && i.belangrijk && i.ookAanGezagsouder && !i.belangKindVerzet

/-- Lid 2: na een weigering kan de rechter de verstrekking bevelen, maar nooit tegen het belang van het kind. Dat de derde de informatie ook de andere ouder zou weigeren, is voor de rechter geen dwingende afwijzingsgrond. -/
@[artikel "1:377c" 2]
def art1_377c_lid2_magBevelen (i : Informatieverzoek) : Bool := !i.belangKindVerzet

/-- **De ouder zonder gezag krijgt nooit meer te horen dan de ouder met gezag, tenzij de rechter het beveelt.** -/
theorem art1_377c_nietMeer (i : Informatieverzoek) (h : i.moetGeven = true) : i.ookAanGezagsouder = true ∧ art1_377c_lid2_magBevelen i = true := by
  simp [Informatieverzoek.moetGeven] at h; simp [art1_377c_lid2_magBevelen, h]

/-- Art. 1:377d: de omgang begint als de beschikking werkt (zie `gezagsingang`), en bij een beslissing over gezag niet eerder dan dat gezag. -/
@[artikel "1:377d" 1, artikel "1:377d" 2]
def art1_377d_begint (gewijsde : Dag) (voorraadVerzonden : Option Dag) (gezagBegint : Option Dag) : Dag := gezagsingang gewijsde voorraadVerzonden (gezagBegint.getD 0)

/-- Een ontzegging van omgang. -/
@[artikel "1:377e" 2, artikel "1:377e" 3]
structure Ontzegging where
  gewijsde : Dag
  /-- De duur waarvoor is ontzegd, in jaren; `none`: onbepaald. -/
  jaren : Option Nat := none
  /-- De ouder is verdacht van of veroordeeld voor het doden van de andere ouder. -/
  dodingAndereOuder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:377e lid 3: de langere wachttijd geldt bij doding en een ontzegging van twee jaar of meer. Een ontzegging voor onbepaalde tijd is hier als "twee jaar of meer" gelezen; de tekst zegt dat niet uitdrukkelijk. -/
@[artikel "1:377e" 3]
def Ontzegging.langeWachttijd (o : Ontzegging) : Bool := o.dodingAndereOuder && o.jaren.all (2 ≤ ·)

/-- Wie een nieuwe beslissing vraagt na een ontzegging. -/
@[artikel "1:377e" 1, artikel "1:377e" 2]
inductive Wijzigingsverzoeker where
  | ouder
  | biologischeOuderNauweBetrekking
  | anderNauweBetrekking
  deriving DecidableEq, Repr

/-- Art. 1:377e: mag de rechtbank wijzigen? Altijd bij gewijzigde omstandigheden of onjuiste gegevens (lid 1). Zonder die grond na een jaar, voor een ouder of biologische ouder (lid 2), en na twee jaar in het geval van lid 3. Lid 3 zegt "onverminderd het eerste lid", dus nieuwe
omstandigheden tellen ook dan meteen. -/
@[artikel "1:377e" 1, artikel "1:377e" 2, artikel "1:377e" 3]
def Ontzegging.wijzigbaar (o : Ontzegging) (door : Wijzigingsverzoeker) (op : Dag) (grond : Bool) : Bool :=
  grond || (door != .anderNauweBetrekking && decide (Kalender.jarenLater o.gewijsde (if o.langeWachttijd then 2 else 1) ≤ op))

/-- **Een vader kan een jaar na de ontzegging zonder nieuwe feiten opnieuw proberen, een grootouder nooit.** -/
theorem art1_377e_grootouder (o : Ontzegging) (op : Dag) : o.wijzigbaar .anderNauweBetrekking op false = false := by simp [Ontzegging.wijzigbaar]

/-- Bij doding van de andere ouder en een ontzegging van twee jaar is dat na twee jaar, bij een ontzegging van een jaar al na een jaar. -/
theorem art1_377e_doding :
    let g := Datum.nr ⟨2022, 6, 1⟩; let nu := Datum.nr ⟨2024, 2, 9⟩
    (⟨g, some 2, true⟩ : Ontzegging).wijzigbaar .ouder nu false = false ∧ (⟨g, some 1, true⟩ : Ontzegging).wijzigbaar .ouder nu false = true := by decide +kernel

/-- Art. 1:377g (en 1:253a lid 4): de informele rechtsingang van het kind: vanaf twaalf jaar, of jonger als het zijn belangen redelijk kan waarderen, kan de rechter op zijn wens ambtshalve beslissen of wijzigen. -/
@[artikel "1:377g", artikel "1:253a" 4]
def art1_377g_ambtshalve (steltPrijsOp : Bool) (leeftijd : Nat) (redelijkeWaardering : Bool) : Bool := steltPrijsOp && (AanleidingGezag.kind leeftijd redelijkeWaardering).kan

end Wetgeving.BurgerlijkWetboek
