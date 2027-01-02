import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 10, art. 10:108 tot en met 10:111: erkenning, gevolgen en omzetting van een buitenlandse adoptie

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Adopties volgens het Haags Adoptieverdrag van 1993 vallen hierbuiten (art. 10:107).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De gewone verblijfplaats (de naam van een staat) bij het verzoek tot adoptie en bij de uitspraak. -/
@[artikel "10:108" 1]
structure Verblijf where
  bijVerzoek : String
  bijUitspraak : String
  deriving DecidableEq, Repr

/-- "zowel ten tijde van het verzoek tot adoptie als ten tijde van de uitspraak" in deze staat. -/
@[artikel "10:108" 1]
def Verblijf.steedsIn (v : Verblijf) (staat : String) : Bool := v.bijVerzoek == staat && v.bijUitspraak == staat

/-- Een buitenlandse beslissing die een adoptie tot stand bracht. -/
@[artikel "10:108", artikel "10:109"]
structure Adoptiebeslissing where
  /-- De staat waarvan de bevoegde autoriteit de adoptie uitsprak. -/
  staat : String
  autoriteitBevoegd : Bool := true
  kind : Verblijf
  ouders : Verblijf
  /-- Art. 10:108 lid 2 onder a: behoorlijk onderzoek en behoorlijke rechtspleging gingen vooraf. -/
  behoorlijk : Bool := true
  /-- Art. 10:108 lid 2 onder b: ook erkend in de staat waar de andere kant (kind of ouders) woonde. -/
  erkendAndereStaat : Bool := false
  /-- Art. 10:108 lid 2 onder c en lid 3: kennelijk in strijd met de openbare orde, zoals bij een schijnhandeling. Alleen een ander toegepast recht is
  geen reden (lid 4). -/
  strijdOpenbareOrde : Bool := false
  schijnhandeling : Bool := false
  /-- Art. 10:109 lid 1 onder a: de Wet opneming buitenlandse kinderen ter adoptie is in acht genomen. -/
  wetOpnemingNageleefd : Bool := false
  /-- Art. 10:109 lid 1 onder b: de erkenning is in het kennelijk belang van het kind. -/
  belangKind : Bool := false
  /-- Art. 10:109 lid 2: de rechter heeft vastgesteld dat aan de voorwaarden is voldaan. -/
  rechterVastgesteld : Bool := false
  deriving DecidableEq, Repr

namespace Adoptiebeslissing

/-- Art. 10:109 lid 1, aanhef: het kind woonde steeds in de staat van de uitspraak en de ouders in Nederland. -/
@[artikel "10:109" 1]
def oudersInNederland (a : Adoptiebeslissing) : Bool := a.kind.steedsIn a.staat && a.ouders.steedsIn "Nederland"

/-- Art. 10:108 lid 2 onder a en c en lid 3: geen van deze gronden om erkenning te onthouden. -/
@[artikel "10:108" 2, artikel "10:108" 3]
def geenWeigeringsgrond (a : Adoptiebeslissing) : Bool := a.behoorlijk && !a.strijdOpenbareOrde && !a.schijnhandeling

/-- Art. 10:108: erkend van rechtswege. Woonde maar één kant steeds in de staat van de uitspraak, dan moet ook de staat van de andere kant de adoptie
erkennen. Leeskeuze: woonden de ouders in Nederland, dan geldt alleen art. 10:109; anders zou erkenning in Nederland afhangen van erkenning in Nederland. -/
@[artikel "10:108" 1, artikel "10:108" 2, artikel "10:108" 3]
def erkendVanRechtswege (a : Adoptiebeslissing) : Bool :=
  let k := a.kind.steedsIn a.staat
  let o := a.ouders.steedsIn a.staat
  a.autoriteitBevoegd && !a.oudersInNederland && ((k && o) || ((k || o) && a.erkendAndereStaat)) && a.geenWeigeringsgrond

/-- Art. 10:109: woonden de ouders in Nederland, dan is erkenning alleen mogelijk na toetsing door de rechter. -/
@[artikel "10:109" 1, artikel "10:109" 2]
def erkendDoorRechter (a : Adoptiebeslissing) : Bool :=
  a.autoriteitBevoegd && a.oudersInNederland && a.wetOpnemingNageleefd && a.belangKind && a.geenWeigeringsgrond && a.rechterVastgesteld

vereist WetOpnemingBuitenlandseKinderenTerAdoptie voor erkendDoorRechter omdat "art. 10:109 lid 1 onder a eist dat de bepalingen van die wet in acht zijn genomen; of dat zo is, is nu invoer"

/-- **Koppelpunt Rijkswet op het Nederlanderschap 5b**: de adoptie voldoet aan art. 10:108 of 10:109. -/
@[artikel "10:108", artikel "10:109"]
def erkend (a : Adoptiebeslissing) : Bool := a.erkendVanRechtswege || a.erkendDoorRechter

/-- **Wie vanuit Nederland in het buitenland adopteert, kan de Nederlandse rechter niet overslaan.** -/
theorem art10_109_nietZonderRechter (a : Adoptiebeslissing) (h : a.oudersInNederland = true) (hr : a.rechterVastgesteld = false) : a.erkend = false := by
  simp [erkend, erkendVanRechtswege, erkendDoorRechter, h, hr]

/-- **Een schijnadoptie wordt langs geen van beide wegen erkend.** -/
theorem art10_108_schijn (a : Adoptiebeslissing) (h : a.schijnhandeling = true) : a.erkend = false := by
  simp [erkend, erkendVanRechtswege, erkendDoorRechter, geenWeigeringsgrond, h]

/-- **Verhuizen tijdens de procedure kost een voorwaarde.** Woonde iedereen steeds in België, dan volgt erkenning vanzelf. Verhuisde het gezin
voor de uitspraak naar Frankrijk en bleef het kind in België, dan moet ook een andere staat de adoptie erkennen. -/
theorem art10_108_verhuisd : let a : Adoptiebeslissing := { staat := "België", kind := ⟨"België", "België"⟩, ouders := ⟨"België", "België"⟩ }
    a.erkend = true ∧ { a with ouders := ⟨"België", "Frankrijk"⟩ }.erkend = false ∧
    { a with ouders := ⟨"België", "Frankrijk"⟩, erkendAndereStaat := true }.erkend = true := by decide

end Adoptiebeslissing

/-- Art. 10:111 met 10:110 lid 2: een zwakke adoptie, die de oude familiebanden in stand liet, kan worden omgezet in een Nederlandse als het kind hier woont
en voor permanent verblijf bij de adoptiefouders is toegelaten. `toestemming`: de vereiste toestemming van de ouders is er (art. 10:105 lid 2). -/
@[artikel "10:111"]
def art10_111_omzettingMogelijk (verbreektBetrekkingen woontInNederland permanentToegelaten toestemming : Bool) : Bool :=
  !verbreektBetrekkingen && woontInNederland && permanentToegelaten && toestemming

/-- **Een sterke adoptie valt niet om te zetten**, en een kind dat hier tijdelijk is ook niet. -/
theorem art10_111_grenzen (v w p t : Bool) (h : v = true ∨ p = false) : art10_111_omzettingMogelijk v w p t = false := by
  rcases h with rfl | rfl <;> simp [art10_111_omzettingMogelijk]

/-- Wat de erkenning van een buitenlandse adoptie meebrengt (art. 10:110 lid 1). -/
structure Adoptiegevolg where
  /-- a: de familierechtelijke betrekkingen met de adoptiefouders en, in voorkomend geval, hun bloedverwanten. -/
  betrekkingenMetAdoptiefouders : Bool
  /-- b: het gezag van de adoptiefouders. -/
  gezag : Bool
  /-- c: de verbreking van de banden met moeder en vader en hun bloedverwanten. -/
  oudeBandenVerbroken : Bool
  deriving DecidableEq, Repr

/-- Art. 10:110: de erkenning van art. 10:108 en 10:109 houdt de gevolgen van lid 1 in. De oude banden zijn hier alleen verbroken als de adoptie dat
gevolg had waar zij plaatsvond (`verbreektDaar`, lid 1 onder c en lid 2). Zonder erkenning heeft zij hier geen van deze gevolgen. -/
@[artikel "10:110" 1, artikel "10:110" 2]
def art10_110_gevolgen (a : Adoptiebeslissing) (verbreektDaar : Bool) : Adoptiegevolg :=
  ⟨a.erkend, a.erkend, a.erkend && verbreektDaar⟩

/-- **Een zwakke adoptie blijft hier zwak:** de adoptiefouders krijgen gezag, de oude banden blijven, en dan kan zij worden omgezet
(art. 10:111). -/
theorem art10_110_lid2_zwak (a : Adoptiebeslissing) (h : a.erkend = true) :
    art10_110_gevolgen a false = ⟨true, true, false⟩ ∧
    art10_111_omzettingMogelijk (art10_110_gevolgen a false).oudeBandenVerbroken true true true = true ∧
    art10_111_omzettingMogelijk (art10_110_gevolgen a true).oudeBandenVerbroken true true true = false := by
  simp [art10_110_gevolgen, art10_111_omzettingMogelijk, h]

end Wetgeving.BurgerlijkWetboek
