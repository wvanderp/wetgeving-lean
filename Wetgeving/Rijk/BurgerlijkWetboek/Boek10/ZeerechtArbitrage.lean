import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Goederenrecht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Verbintenissen

/-!
# Burgerlijk Wetboek Boek 10, titel 15 en 16: zeerecht, binnenvaartrecht, luchtrecht en arbitrage (art. 10:160 t/m 10:167)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Het Verdrag van Genève 1948 heeft geen map; art. 400 van Boek 8 (elektronisch cognossement) staat niet in Lean.

Gekozen lezingen:
- Art. 10:160 lid 2: een vordering gaat voor hypotheek alleen als zij dat ook naar Nederlands recht doet; zij houdt anders haar voorrang, maar
  achter de hypotheek.
- Art. 10:166: "of naar het recht van de plaats van arbitrage" geldt ook als partijen wel een recht hebben gekozen; het recht van de
  rechtsbetrekking telt alleen zonder keuze.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 10:160 lid 1: of en tot welke omvang een vordering bestaat, bij verdeling van de opbrengst van een teboekstaand schip. -/
@[artikel "10:160" 1]
def art10_160_bestaan (vorderingsrecht : Staat) : Staat := vorderingsrecht

/-- **Het bestaan volgt het recht van de vordering, ook al volgt het voorrecht het register** (lid 2). -/
theorem art10_160_lid1 : art10_160_bestaan "V" = "V" := rfl

/-- Het voorrecht van een vordering op een schip (art. 10:160). -/
structure Scheepsvoorrecht where
  /-- Naar het recht van de staat van teboekstelling. -/
  voorrechtDaar : Bool
  /-- Volgens dat recht boven hypotheek. -/
  bovenHypotheekDaar : Bool
  /-- Ook naar Nederlands recht boven hypotheek. -/
  bovenHypotheekNL : Bool
  /-- Naar het recht dat de vordering beheerst op het schip bevoorrecht. -/
  bevoorrechtNaarVorderingsrecht : Bool
  deriving DecidableEq, Repr

/-- Art. 10:160 lid 2 en 3: de voorrang volgens het recht van teboekstelling, niet zonder voorrecht naar het eigen recht van de vordering. -/
@[artikel "10:160" 2, artikel "10:160" 3]
def Scheepsvoorrecht.voorrang (s : Scheepsvoorrecht) : Bool := s.voorrechtDaar && s.bevoorrechtNaarVorderingsrecht

/-- Art. 10:160 lid 2: boven hypotheek alleen wat ook naar Nederlands recht daarboven gaat. -/
@[artikel "10:160" 2]
def Scheepsvoorrecht.bovenHypotheek (s : Scheepsvoorrecht) : Bool := s.voorrang && s.bovenHypotheekDaar && s.bovenHypotheekNL

/-- **Nederland is de bovengrens boven de hypotheek,** en zonder voorrecht naar het eigen recht geen voorrang. -/
theorem art10_160_grenzen : Scheepsvoorrecht.bovenHypotheek ⟨true, true, true, true⟩ = true ∧
    Scheepsvoorrecht.bovenHypotheek ⟨true, true, false, true⟩ = false ∧ Scheepsvoorrecht.voorrang ⟨true, true, false, true⟩ = true ∧
    Scheepsvoorrecht.voorrang ⟨true, true, true, false⟩ = false ∧ Scheepsvoorrecht.bovenHypotheek ⟨false, true, true, true⟩ = false := by decide

/-- Art. 10:160 lid 4: lid 2 en 3 gelden ook voor de verhaalbaarheid van een vordering op het schip. -/
@[artikel "10:160" 4]
def art10_160_verhaalbaar (verhaalbaarNaarRegister verhaalbaarNaarVorderingsrecht : Bool) : Bool :=
  verhaalbaarNaarRegister && verhaalbaarNaarVorderingsrecht

theorem art10_160_lid4 : art10_160_verhaalbaar true true = true ∧ art10_160_verhaalbaar true false = false ∧
    art10_160_verhaalbaar false true = false := by decide

/-- Art. 10:161: kan wie buiten overeenkomst wordt aangesproken zich op een exploitatieovereenkomst beroepen? Naar het recht van de vordering, maar tussen
twee partijen bij dezelfde overeenkomst naar het recht daarvan. -/
@[artikel "10:161" 1, artikel "10:161" 2]
def art10_161_recht (vordering overeenkomst : Staat) (partijenBijDezelfde : Bool) : Staat :=
  if partijenBijDezelfde then overeenkomst else vordering

theorem art10_161 : art10_161_recht "V" "O" false = "V" ∧ art10_161_recht "V" "O" true = "O" := by decide

/-- Art. 10:162 lid 1 en 2: wie bij een cognossement als vervoerder verbonden of drager van de rechten is, volgt het recht van de loshaven, ongeacht
een rechtskeuze; voor het ter beschikking stellen en de inlading dat van de laadhaven. `inlading`: de vraag gaat daarover. -/
@[artikel "10:162" 1, artikel "10:162" 2]
def art10_162_recht (loshaven laadhaven : Staat) (_rechtskeuze : Option Staat) (inlading : Bool) : Staat :=
  if inlading then laadhaven else loshaven

/-- **Een rechtskeuze verandert niets;** de laadhaven telt alleen voor de inlading. -/
theorem art10_162_haven (k k' : Option Staat) (b : Bool) : art10_162_recht "L" "I" k b = art10_162_recht "L" "I" k' b ∧
    art10_162_recht "L" "I" k false = "L" ∧ art10_162_recht "L" "I" k true = "I" := by
  simp [art10_162_recht]

/-- Art. 10:163: het retentierecht van de vervoerder en het gerechtelijk onderzoek bij aflevering volgen het recht van de loshaven, wat het recht van de
vervoerovereenkomst ook is. -/
@[artikel "10:163"]
def art10_163_recht (_vervoerrecht loshaven : Staat) : Staat := loshaven

/-- **Bij het retentierecht van de vervoerder wijkt art. 10:129:** niet de onderliggende verhouding beslist, maar de loshaven. -/
theorem art10_163_naast129 (v v' l : Staat) : art10_163_recht v l = art10_163_recht v' l := rfl

/-- Art. 10:164: bij een aanvaring in volle zee, voor zover Rome II haar niet bestrijkt, en bij schade door een zeeschip zonder aanvaring: het recht
van de staat waar de vordering wordt ingesteld. -/
@[artikel "10:164"]
def art10_164_recht (gedektDoorRomeII : Option Staat) (forum : Staat) : Staat := gedektDoorRomeII.getD forum

theorem art10_164 : art10_164_recht (some "R") "F" = "R" ∧ art10_164_recht none "F" = "F" := by decide

/-- Art. 10:165 lid 1 en 2: rechten op luchtvaartuigen uit het Verdrag van Genève worden erkend, maar niet ten nadele van een beslaglegger of executiekoper
als de geëxecuteerde ze vestigde of overdroeg terwijl hij van het beslag wist. -/
@[artikel "10:165" 1, artikel "10:165" 2]
def art10_165_werktTegen (volgensVerdrag tegenBeslagleggerOfKoper doorGeexecuteerde kendeBeslag : Bool) : Bool :=
  volgensVerdrag && !(tegenBeslagleggerOfKoper && doorGeexecuteerde && kendeBeslag)

/-- **De geëxecuteerde kan het beslag niet uithollen,** tegenover anderen werkt het recht gewoon. -/
theorem art10_165_beslag : art10_165_werktTegen true true true true = false ∧ art10_165_werktTegen true true true false = true ∧
    art10_165_werktTegen true false true true = true ∧ art10_165_werktTegen true true false true = true ∧
    art10_165_werktTegen false false false false = false := by decide

/-- Art. 10:166: een arbitrageovereenkomst is materieel geldig als zij geldig is naar het gekozen recht, naar het recht van de plaats van arbitrage, of zonder
keuze naar het recht van de rechtsbetrekking. "In afwijking van artikel 154": Rome I overeenkomstig geldt hier niet. `geldig`: invoer, per recht. -/
@[artikel "10:166"]
def art10_166_geldig (gekozen : Option Staat) (zetel betrekking : Staat) (geldig : Staat → Bool) : Bool :=
  gekozen.any geldig || geldig zetel || (gekozen.isNone && geldig betrekking)

/-- **Een geldigheid naar een van de rechten volstaat** (in favorem), maar met een keuze telt het recht van de rechtsbetrekking niet. -/
theorem art10_166_inFavorem :
    art10_166_geldig (some "K") "Z" "B" (· == "K") = true ∧ art10_166_geldig (some "K") "Z" "B" (· == "Z") = true ∧
    art10_166_geldig (some "K") "Z" "B" (· == "B") = false ∧ art10_166_geldig none "Z" "B" (· == "B") = true ∧
    art10_166_geldig none "Z" "B" (fun _ => false) = false := by decide

/-- Art. 10:167: een staat, publiekrechtelijke rechtspersoon of staatsonderneming kan niet met zijn eigen regels zijn bekwaamheid, bevoegdheid of de
arbitreerbaarheid betwisten als de wederpartij die regels niet kende en niet behoorde te kennen. -/
@[artikel "10:167"]
def art10_167_beroepMogelijk (overheidspartij wederpartijKende behoordeTeKennen : Bool) : Bool :=
  !(overheidspartij && !wederpartijKende && !behoordeTeKennen)

/-- **Alleen een overheidspartij, en alleen tegen een onwetende wederpartij, verliest dit beroep.** -/
theorem art10_167 : art10_167_beroepMogelijk true false false = false ∧ art10_167_beroepMogelijk true true false = true ∧
    art10_167_beroepMogelijk true false true = true ∧ art10_167_beroepMogelijk false false false = true := by decide

end Wetgeving.BurgerlijkWetboek
