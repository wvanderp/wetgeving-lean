import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Naamgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Nietigverklaring

/-!
# Burgerlijk Wetboek Boek 1, titel 5A: het geregistreerd partnerschap (art. 1:80a–1:80g)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Veel regels gelden "van overeenkomstige toepassing". `art1_80_vanToepassing` zegt welke; zo is te zien waar het partnerschap van het huwelijk afwijkt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 1:80a lid 4–7, 1:80b en 1:80g lid 2: de artikelen (nummer en letter) over het aangaan van een huwelijk die ook voor het partnerschap gelden. -/
@[artikel "1:80a" 4, artikel "1:80a" 5, artikel "1:80a" 6, artikel "1:80a" 7]
def art1_80a_vanToepassing : List String :=
  ["1:31", "1:32", "1:37", "1:38", "1:39", "1:41", "1:41a", "1:44", "1:45", "1:45a", "1:46", "1:48", "1:49", "1:51", "1:52", "1:54", "1:55", "1:56", "1:58",
   "1:62", "1:63", "1:64", "1:65", "1:66", "1:69", "1:70", "1:71", "1:71a", "1:72", "1:73", "1:74", "1:75", "1:76", "1:77", "1:78", "1:79", "1:80"]

/-- **Partners hoeven elkaar niets te beloven, en de kerk hoeft niet te wachten**: het jawoord (art. 1:67) en het verbod op een kerkelijke plechtigheid vooraf (art. 1:68) gelden niet
voor een partnerschap. Ook de verklaring van huwelijksbevoegdheid (art. 1:49a) niet. -/
theorem art1_80a_geenJawoord :
    art1_80a_vanToepassing.contains "1:67" = false ∧ art1_80a_vanToepassing.contains "1:68" = false ∧ art1_80a_vanToepassing.contains "1:49a" = false := by decide

/-- Art. 1:80a lid 1 en 2: de beletselen voor een partnerschap zijn die voor een huwelijk; ook wie al is getrouwd of geregistreerd kan niet. Het geslacht telt niet. -/
@[artikel "1:80a" 1, artikel "1:80a" 2, artikel "1:80a" 5]
def art1_80a_beletselen (h : Huwelijksvoornemen) : List Huwelijksbeletsel := h.beletselen

/-- Art. 1:80a lid 4: beletselen waarbij het openbaar ministerie moet stuiten en, volgens de laatste zin, de ambtenaar niet mag meewerken: art. 1:31, 1:32, 1:41 en lid 1 en 2. -/
@[artikel "1:80a" 4]
def art1_80a_lid4_weigeren (b : Huwelijksbeletsel) : Bool := b.omMoetStuiten

/-- **Bij een ontbrekende verklaring van neef en nicht mag de ambtenaar geen huwelijk sluiten, maar lid 4 verbiedt hem de registratie niet.** Art. 1:41a geldt wel (lid 5), maar ontbreekt in de lijst
waar art. 1:57 hem voor het huwelijk wel noemt. Bij gebrek aan vrije toestemming is het omgekeerd: daar noemt lid 4 een verbod dat art. 1:57 niet kent. -/
theorem art1_80a_lid4_verschil :
    art1_80a_vanToepassing.contains "1:41a" = true ∧ Huwelijksbeletsel.verreVerwant.ambtenaarWeigert = true ∧ art1_80a_lid4_weigeren .verreVerwant = false := by decide

/-- Art. 1:80a lid 3: de registratie gebeurt met een akte van een ambtenaar van de burgerlijke stand. -/
@[artikel "1:80a" 3, artikel "1:80a" 4]
def art1_80a_registreren (h : Huwelijksvoornemen) (vrijeToestemming aktegemaakt : Bool) : Bool := (art1_80a_beletselen h).isEmpty && vrijeToestemming && aktegemaakt

/-- Art. 1:80b: titel 6, 7 en 8 (rechten en plichten, gemeenschap, huwelijkse voorwaarden) gelden ook voor partners, zonder de scheiding van tafel en bed. -/
@[artikel "1:80b"]
def art1_80b_titelGeldt (titel : Nat) (overScheidingVanTafelEnBed : Bool) : Bool := decide (6 ≤ titel) && decide (titel ≤ 8) && !overScheidingVanTafelEnBed

/-! ## Het einde (art. 1:80c–1:80e) -/

/-- Art. 1:80c lid 1: hoe een partnerschap eindigt. -/
@[artikel "1:80c" 1]
inductive Partnerschapseinde where
  | dood
  /-- b: de vermiste of dood verklaarde leeft nog, en de achterblijver gaat een nieuw partnerschap of huwelijk aan. -/
  | nieuweRelatieNaVermissing
  /-- c: buiten de rechter om, met een ondertekende verklaring van beiden en een advocaat of notaris. -/
  | wederzijdsGoedvinden
  | ontbindingDoorRechter
  | omzettingInHuwelijk
  deriving DecidableEq, Repr

/-- Koppeling met art. 1:9 lid 2: na c en d kan de rechter het gebruik van de naam ontnemen. -/
@[artikel "1:80c" 1]
def Partnerschapseinde.voorNaamgebruik : Partnerschapseinde → Art1_9_Einde
  | .wederzijdsGoedvinden | .ontbindingDoorRechter => .partnerschapArt80c_c_d
  | _ => .anders

/-- **Na een partnerschap kan de naam ook worden ontnomen als er kinderen zijn, na een huwelijk niet.** Art. 1:9 lid 2 stelt de eis dat er geen afstammelingen leven alleen aan de
echtscheiding. Na een nieuwe band (`n`) valt er niets meer te ontnemen. -/
theorem art1_80c_naamMetKinderen (n : Bool) :
    art1_9_lid2_kanOntnemen (.geeindigd Partnerschapseinde.ontbindingDoorRechter.voorNaamgebruik n) true true = !n ∧
      art1_9_lid2_kanOntnemen (.geeindigd (.echtscheiding true) n) true true = false := by cases n <;> exact ⟨rfl, rfl⟩

/-- Een beëindiging met wederzijds goedvinden. -/
@[artikel "1:80c" 1, artikel "1:80c" 2, artikel "1:80c" 3, artikel "1:80d" 1, artikel "1:80d" 3]
structure BeeindigingGoedvinden where
  getekendDoorBeiden : Bool := true
  getekendDoorAdvocaatOfNotaris : Bool := true
  /-- Art. 1:80d lid 1: allebei verklaard dat de relatie duurzaam is ontwricht en dat zij haar willen beëindigen. -/
  ontwrichtingVerklaard : Bool := true
  /-- Art. 1:80c lid 3 onder a: al dan niet samen gezag over een gezamenlijk kind. -/
  gezagOverGezamenlijkKind : Bool := false
  /-- Lid 3 onder b: samen gezag op grond van art. 1:253sa of 1:253t. -/
  gezagSamenMetPartner : Bool := false
  overeenkomst : Dag
  ontvangenDoorAmbtenaar : Dag
  /-- Lid 2: hier aangegaan, of anders voldaan aan art. 4 lid 4 van het Wetboek van Burgerlijke Rechtsvordering. -/
  inNederlandAangegaan : Bool := true
  rechtsmachtAlsRechter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:80c lid 2 en 3 en 1:80d lid 1 en 3: mag de ambtenaar de verklaring inschrijven? Zij moet er binnen drie maanden na de overeenkomst zijn. Afspraken over geld, huis, verdeling en
pensioen (lid 1 onder a–d) horen erbij, maar niet op straffe van nietigheid. -/
@[artikel "1:80c" 1, artikel "1:80c" 2, artikel "1:80c" 3, artikel "1:80d" 1, artikel "1:80d" 3]
def BeeindigingGoedvinden.inschrijven (b : BeeindigingGoedvinden) : Bool :=
  b.getekendDoorBeiden && b.getekendDoorAdvocaatOfNotaris && b.ontwrichtingVerklaard && !b.gezagOverGezamenlijkKind && !b.gezagSamenMetPartner &&
    decide (b.overeenkomst ≤ b.ontvangenDoorAmbtenaar) && decide (b.ontvangenDoorAmbtenaar ≤ Kalender.maandenLater b.overeenkomst 3) &&
    (b.inNederlandAangegaan || b.rechtsmachtAlsRechter)

/-- **Partners met gezag over een gezamenlijk kind moeten naar de rechter.** -/
theorem art1_80c_lid3_metKind (b : BeeindigingGoedvinden) (h : b.gezagOverGezamenlijkKind = true) : b.inschrijven = false := by
  simp [BeeindigingGoedvinden.inschrijven, h]

vereist WetboekVanBurgerlijkeRechtsvordering art "4" lid 4 voor BeeindigingGoedvinden.inschrijven omdat "art. 1:80c lid 2: rechtsmacht bij een buitenlands partnerschap"

/-- Art. 1:80d lid 2 en 1:80e lid 1: welke regels over echtscheiding gelden. `rechter`: ontbinding door de rechter; anders met wederzijds goedvinden. -/
@[artikel "1:80d" 2, artikel "1:80e" 1]
def art1_80de_vanToepassing (rechter : Bool) : List String :=
  if rechter then ["1:151", "1:153", "1:154", "1:155", "1:156", "1:157", "1:158", "1:159", "1:159a", "1:160", "1:164", "1:165"]
  else ["1:155", "1:157", "1:158", "1:159", "1:159a", "1:160", "1:164"]

/-- **Voor wie zonder rechter uit elkaar gaat, wijst art. 1:80d niet naar de alimentatie door de rechter (art. 1:156) en het voortgezet gebruik van de woning (art. 1:165).** Letterlijk gelezen gelden die alleen
bij ontbinding door de rechter, en moeten partners het zelf regelen (art. 1:158). -/
theorem art1_80d_geenArt156 :
    (art1_80de_vanToepassing false).contains "1:156" = false ∧ (art1_80de_vanToepassing false).contains "1:165" = false ∧
      (art1_80de_vanToepassing false).all (art1_80de_vanToepassing true).contains = true := by decide

/-- Art. 1:80f: wie na het einde opnieuw met elkaar een partnerschap aangaat of trouwt, wordt behandeld alsof er geen einde was; handelingen uit de tussentijd worden beoordeeld naar hun eigen
moment (zo ook art. 1:99 lid 3, 1:166 en 1:176 lid 2). `true`: de regels van tijdens de relatie. -/
@[artikel "1:80f", artikel "1:166", artikel "1:176" 2]
def regelsTijdensRelatie (einde nieuw : Dag) (rechtshandelingOp : Option Dag) : Bool :=
  match rechtshandelingOp with
  | some d => decide (d < einde) || decide (nieuw ≤ d)
  | none => true

/-! ## Omzetting (art. 1:80g) -/

/-- Art. 1:80g lid 1: waar de omzetting gebeurt: elke gemeente, maar Den Haag als beide partners buiten Nederland wonen en er een Nederlander bij is. Zij verschijnen in persoon of met een
gevolmachtigde (lid 2, art. 1:65 en 1:66). -/
@[artikel "1:80g" 1, artikel "1:80g" 2]
def art1_80g_omzetten (beidenGemeld wonenBuitenNederland eenNederlander inPersoonOfGevolmachtigd : Bool) (gemeente : String) : Bool :=
  beidenGemeld && inPersoonOfGevolmachtigd && (!wonenBuitenNederland || (eenNederlander && gemeente == "'s-Gravenhage"))

/-- Art. 1:80g lid 3: op het moment van de akte eindigt het partnerschap en begint het huwelijk; er zit dus geen dag tussen. Banden met kinderen van vóór de omzetting blijven zoals zij zijn. -/
@[artikel "1:80g" 3]
def art1_80g_statusOp (geregistreerd omgezet op : Dag) : Option Partnerschapseinde × Bool × Bool :=
  let partnerschap := decide (geregistreerd ≤ op) && decide (op < omgezet)
  let huwelijk := decide (omgezet ≤ op)
  (if huwelijk then some .omzettingInHuwelijk else none, partnerschap, huwelijk)

theorem art1_80g_naadloos (g o op : Dag) (h : g ≤ op) :
    ((art1_80g_statusOp g o op).2.1 != (art1_80g_statusOp g o op).2.2) = true := by
  simp only [art1_80g_statusOp]
  by_cases h2 : o ≤ op
  · simp [h2, Nat.not_lt.2 h2]
  · simp [h2, h, Nat.not_le.1 h2]

/-- **Omzetten kan maar één kant op**: art. 1:80g zet een partnerschap om in een huwelijk. Afdeling 5A van titel 5, "Omzetting van een huwelijk in een geregistreerd partnerschap", staat nog in de wet
maar haar enige artikel (1:77a) is vervallen. -/
theorem art1_80g_eenRichting (g o op : Dag) (h : o ≤ op) : (art1_80g_statusOp g o op).2.1 = false := by
  simp [art1_80g_statusOp, Nat.not_lt.2 h]

end Wetgeving.BurgerlijkWetboek
