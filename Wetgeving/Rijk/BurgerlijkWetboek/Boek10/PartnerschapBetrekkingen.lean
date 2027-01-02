import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeregistreerdPartnerschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.HuwelijkBetrekkingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Partnerschap

/-!
# Burgerlijk Wetboek Boek 10, titel 4, afdeling 1 tot en met 4: het aangaan, de erkenning en de betrekkingen (art. 10:60, 10:63 t/m 10:85)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Art. 10:61 en 10:62 staan in `Partnerschap.lean`. Art. 10:67 tot en met 10:69, 10:71 tot en met 10:78, 10:80 en 10:82 tot en met 10:84 zijn
vervallen. Verordening (EU) 2016/1104 staat niet in Lean; wat zij aanwijst, is invoer.

Gekozen lezing: bij art. 10:60 lid 3 telt de bevoegdheid van de buitenlandse diplomaat alleen als geen van de partijen uitsluitend of mede
Nederlander is; het lid zegt dat zelf, anders dan art. 10:30 dat bij het huwelijk "een van" noemt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Afdeling 1: het aangaan in Nederland (art. 10:60) -/

/-- Art. 10:60 lid 1 en 2: het aangaan in Nederland is onderworpen aan art. 1:80a; ook de bevoegdheid van elk van de partners wordt door het
Nederlandse recht beheerst, welke nationaliteit zij ook hebben. -/
@[artikel "10:60" 1, artikel "10:60" 2]
def art10_60_aangaan (h : Huwelijksvoornemen) (d : Huwelijksdossier) (v : Voltrekking) (beidenVrij akteOpgemaakt : Bool) : Bool :=
  art1_80a_registreren h d v beidenVrij akteOpgemaakt

/-- Wie meewerkt aan het aangaan (art. 10:60 lid 3). -/
inductive Registreerder where
  | ambtenaarBurgerlijkeStand
  | buitenlandseDiplomaatOfConsul
  | ander
  deriving DecidableEq, Repr

/-- Art. 10:60 lid 3: de ambtenaar van de burgerlijke stand met inachtneming van het Nederlandse recht, of een buitenlandse diplomaat of consul die
volgens het recht van zijn staat meewerkt, als geen van de partijen (mede) Nederlander is. -/
@[artikel "10:60" 3]
def art10_60_lid3_toegelaten (r : Registreerder) (eenPartijNederlander nlRechtInAcht volgensZendstaat : Bool) : Bool :=
  match r with
  | .ambtenaarBurgerlijkeStand => nlRechtInAcht
  | .buitenlandseDiplomaatOfConsul => !eenPartijNederlander && volgensZendstaat
  | .ander => false

/-- **Is een van de partners (ook) Nederlander, dan kan alleen de ambtenaar van de burgerlijke stand het partnerschap aangaan.** -/
theorem art10_60_lid3_nederlander (r : Registreerder) (n z : Bool) :
    art10_60_lid3_toegelaten r true n z = true ↔ r = .ambtenaarBurgerlijkeStand ∧ n = true := by
  cases r <;> simp [art10_60_lid3_toegelaten]

/-- Zonder Nederlander kan ook de buitenlandse diplomaat, als hij volgens het recht van zijn staat handelt. -/
theorem art10_60_lid3_diplomaat : art10_60_lid3_toegelaten .buitenlandseDiplomaatOfConsul false false true = true ∧
    art10_60_lid3_toegelaten .buitenlandseDiplomaatOfConsul false true false = false ∧
    art10_60_lid3_toegelaten .ander false true true = false := by decide

/-- **Wat in Nederland geen registratie volgens art. 1:80a oplevert, levert ook hier niets op,** welk recht de partners ook kennen. -/
theorem art10_60_aangaan_art1_80a (h : Huwelijksvoornemen) (d : Huwelijksdossier) (v : Voltrekking) (b a : Bool) (hb : b = false) :
    art10_60_aangaan h d v b a = false := by
  simp [art10_60_aangaan, art1_80a_registreren, hb]

/-! ## Afdeling 2: erkenning als voorvraag (art. 10:63) -/

/-- Art. 10:63: art. 10:61 en 10:62 gelden ongeacht of de erkenning als hoofdvraag of als voorvraag speelt. -/
@[artikel "10:63"]
def art10_63_erkend (p : BuitenlandsPartnerschap) (_voorvraag : Bool) : Bool := p.erkend

/-- **De voorvraag krijgt geen eigen maatstaf,** anders dan de algemene regel van art. 10:4 over voorvragen. -/
theorem art10_63_zelfdeUitkomst (p : BuitenlandsPartnerschap) : art10_63_erkend p true = art10_63_erkend p false := rfl

/-! ## Afdeling 3: de persoonlijke rechtsbetrekkingen (art. 10:63a t/m 10:66) -/

/-- Art. 10:63a en 10:64 lid 1: deze afdeling gaat alleen over betrekkingen die niet onder Verordening (EU) 2016/1104 vallen. -/
@[artikel "10:63a", artikel "10:64" 1]
def art10_63a_valtOnderAfdeling (onderVerordening : Bool) : Bool := art10_34a_valtOnderAfdeling onderVerordening

/-- Wat onder de partnerschapsverordening valt, krijgt in deze afdeling geen recht. -/
theorem art10_63a_uitsluiting : art10_63a_valtOnderAfdeling true = false ∧ art10_63a_valtOnderAfdeling false = true := by decide

/-- Art. 10:65: zonder aanwijzing geldt voor wie in Nederland registreerde het Nederlandse recht; anders het recht, met internationaal
privaatrecht, van de staat waar het is aangegaan (`volgensIPRDaar`: welk recht dat oplevert, invoer). -/
@[artikel "10:65"]
def art10_65_recht (aangegaanIn : Staat) (volgensIPRDaar : Staat) : Staat :=
  if aangegaanIn = nederland then nederland else volgensIPRDaar

/-- **Bij een buitenlands partnerschap mag het IPR van dat land doorverwijzen,** wat art. 10:5 in het algemeen uitsluit. -/
theorem art10_65_metIPR (s t : Staat) (h : s ≠ nederland) :
    art10_65_recht s t = t ∧ art10_65_recht nederland t = nederland ∧ art10_5_toepassing s (some t) = s := by
  simp [art10_65_recht, h, art10_5_toepassing]

/-- Art. 10:64: een aanwijzing geldt alleen voor een recht dat het geregistreerd partnerschap kent (`kentPartnerschap`, invoer), in de
vorm van een keuze van partnerschapsvermogensrecht (`vorm`, lid 3); anders art. 10:65. -/
@[artikel "10:64" 1, artikel "10:64" 2, artikel "10:64" 3]
def art10_64_recht (aangegaanIn volgensIPRDaar : Staat) (aanwijzing : Option (Staat × Bool × Bool)) : Staat :=
  match aanwijzing with
  | some (s, kentPartnerschap, vorm) => if kentPartnerschap && vorm then s else art10_65_recht aangegaanIn volgensIPRDaar
  | none => art10_65_recht aangegaanIn volgensIPRDaar

/-- **Een recht dat geen geregistreerd partnerschap kent, kan niet worden aangewezen.** -/
theorem art10_64_lid2_kent (s a b : Staat) (v : Bool) : art10_64_recht a b (some (s, false, v)) = art10_65_recht a b ∧
    art10_64_recht a b (some (s, true, false)) = art10_65_recht a b ∧ art10_64_recht a b (some (s, true, true)) = s := by
  simp [art10_64_recht]

/-- Art. 10:66: een andere aanwijzing geldt vanaf dat tijdstip. -/
@[artikel "10:66"]
def art10_66_recht (oud nieuw : Staat) (aanwijzing op : Dag) : Staat := art10_38_recht oud nieuw aanwijzing op

/-- Geen terugwerking, net als bij het huwelijk (art. 10:38). -/
theorem art10_66_alsArt10_38 (oud nieuw : Staat) (d : Dag) :
    art10_66_recht oud nieuw (d + 1) d = oud ∧ art10_66_recht oud nieuw d d = nieuw :=
  art10_38_geenTerugwerking oud nieuw d

/-! ## Afdeling 4: het partnerschapsvermogensrecht (art. 10:70 t/m 10:85) -/

/-- Art. 10:70: de afdeling vult Verordening (EU) 2016/1104 aan. -/
@[artikel "10:70" 1, artikel "10:70" 2]
def art10_70_aanvulling {α : Type} (verordening : Option α) (afdeling : α) : α := art10_1_voorrang verordening afdeling

/-- De verordening gaat voor. -/
theorem art10_70_verordeningVoor : art10_70_aanvulling (some "V") "A" = "V" ∧ art10_70_aanvulling none "A" = "A" := by decide

/-- Art. 10:79: wie vreemd vermogensrecht heeft, kan die verklaring inschrijven in het register van art. 1:116. -/
@[artikel "10:79"]
def art10_79_register (vermogensrecht : Staat) (aangegaanIn : Option WetOpDeRechterlijkeIndeling.Gemeente)
    (volgensAmvb : Option String) : Option Goederenregisterplaats :=
  art10_45_register vermogensrecht aangegaanIn volgensAmvb

/-- Buiten Nederland aangegaan: de rechtbank in Den Haag; Nederlands recht wordt niet ingeschreven. -/
theorem art10_79_buitenland :
    art10_79_register "Frankrijk" none none = some (.griffie .denHaag) ∧ art10_79_register nederland none none = none := by decide

/-- Art. 10:81: het te veel genotene op een goed in het buitenland is te verrekenen, als bij het huwelijk (art. 10:47). -/
@[artikel "10:81"]
def art10_81_voordeel (genoten volgensVerordening : Nat) (afrekening : Bool) : Nat :=
  art10_47_voordeel genoten volgensVerordening afrekening

/-- Alleen het te veel genotene. -/
theorem art10_81_alleenTeveel : art10_81_voordeel 100 60 true = 40 ∧ art10_81_voordeel 60 100 true = 0 := by decide

/-- Art. 10:85: het pensioenrecht bij beëindiging met wederzijds goedvinden of ontbinding volgt het partnerschapsvermogensrecht, behoudens
art. 1 lid 7 van de Wet verevening pensioenrechten bij scheiding (`wvps`). Bij een ander einde geeft dit artikel niets. -/
@[artikel "10:85"]
def art10_85_pensioenrecht (einde : Partnerschapseinde) (vermogensrecht : Staat) (wvps : Option Staat) : Option Staat :=
  if einde = .wederzijdsGoedvinden ∨ einde = .ontbindingDoorRechter then some (art10_51_pensioenrecht vermogensrecht wvps) else none

vereist WetVereveningPensioenrechtenBijScheiding art "1" lid 7 voor art10_85_pensioenrecht omdat "behoudens dat lid volgt het pensioenrecht het partnerschapsvermogensrecht"

/-- **Bij overlijden of omzetting in een huwelijk speelt art. 10:85 niet.** -/
theorem art10_85_einde (v : Staat) : art10_85_pensioenrecht .dood v none = none ∧ art10_85_pensioenrecht .omzettingInHuwelijk v none = none ∧
    art10_85_pensioenrecht .wederzijdsGoedvinden v none = some v ∧ art10_85_pensioenrecht .ontbindingDoorRechter v none = some v := by
  simp [art10_85_pensioenrecht, art10_51_pensioenrecht]

end Wetgeving.BurgerlijkWetboek
