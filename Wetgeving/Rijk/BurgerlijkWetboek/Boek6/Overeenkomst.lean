import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AlgemeneVoorwaarden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 6: overeenkomst, consument en handelaar (art. 6:193a, 6:213 en 6:230g)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:213 lid 1: een overeenkomst is "een meerzijdige rechtshandeling, waarbij een of meer partijen jegens een of meer andere een verbintenis aangaan". -/
@[artikel "6:213" 1]
def art6_213_overeenkomst (r : Rechtshandeling) (gaatVerbintenisAan : Bool) : Bool := r.zijdigheid == .meerzijdig && gaatVerbintenisAan

/-- **Een testament en een opzegging zijn geen overeenkomst**, en een gezamenlijk besluit waaruit geen verbintenis volgt ook niet. -/
theorem art6_213_eenzijdig (r : Rechtshandeling) (v : Bool) (h : r.zijdigheid ≠ .meerzijdig) : art6_213_overeenkomst r v = false ∧
    art6_213_overeenkomst r false = false := by
  cases hz : r.zijdigheid <;> simp_all [art6_213_overeenkomst] <;> rfl

/-- Art. 6:261: de overeenkomst is wederkerig als partijen zich jegens elkaar
verbinden ter verkrijging van de bedongen tegenprestaties. Op andere betrekkingen
met wederzijdse prestaties gelden dezelfde bepalingen als hun aard zich er niet tegen verzet. -/
@[artikel "6:261" 1, artikel "6:261" 2]
def art6_261_wederkerigeRegels (overeenkomst : Option Rechtshandeling)
    (wederzijdseTegenprestaties aardVerzetZich : Bool) : Bool :=
  match overeenkomst with
  | some r => art6_213_overeenkomst r wederzijdseTegenprestaties
  | none => wederzijdseTegenprestaties && !aardVerzetZich

/-- Een eenzijdige rechtshandeling kan geen wederkerige overeenkomst zijn. Op een
andere betrekking met wederzijdse prestaties kan de afdeling wel van toepassing zijn. -/
theorem art6_261_schakeling (r : Rechtshandeling) (h : r.zijdigheid ≠ .meerzijdig) :
    art6_261_wederkerigeRegels (some r) true false = false ∧
    art6_261_wederkerigeRegels none true false = true ∧
    art6_261_wederkerigeRegels none true true = false := by
  simp [art6_261_wederkerigeRegels, (art6_213_eenzijdig r true h).1]

/-! ## Consument en handelaar (art. 6:193a en 6:230g) -/

/-- Art. 6:193a lid 1 onder a en 6:230g lid 1 onder a: "natuurlijk persoon die niet handelt in de uitoefening van een beroep of bedrijf". -/
@[artikel "6:193a" 1, artikel "6:230g" 1]
def Partij.consument (p : Partij) : Bool := p.natuurlijkPersoon && !p.inBeroepOfBedrijf

/-- Art. 6:193a lid 1 onder b: een handelaar handelt zelf in beroep of bedrijf, of ten behoeve van iemand die dat doet. Anders dan bij de handelsovereenkomst is een
rechtspersoon niet vanzelf handelaar. -/
@[artikel "6:193a" 1]
def Partij.handelaar (p : Partij) (voorHandelaar : Bool) : Bool := p.inBeroepOfBedrijf || voorHandelaar

/-- **De consument is overal dezelfde.** Wie het bij oneerlijke handelspraktijken is, is het ook bij algemene voorwaarden (art. 6:236), en sluit nooit een
handelsovereenkomst (art. 6:119a). -/
theorem consument_overal (p q : Partij) (b d : Bool) : p.consument = art6_236_consument p.natuurlijkPersoon p.inBeroepOfBedrijf ∧
    (p.consument = true → art6_119a_handelsovereenkomst b d p q = false) := by
  refine ⟨rfl, fun h => ?_⟩
  simp only [Partij.consument, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [art6_119a_handelsovereenkomst, Partij.handeltZakelijk, h.1, h.2]

/-- **Tussen consument en handelaar zit een gat.** Een hobbyclub met rechtspersoonlijkheid die niet in een bedrijf handelt, is geen van beide, maar sluit wel
handelsovereenkomsten. -/
theorem hobbyclub : let club : Partij := ⟨false, false⟩
    club.consument = false ∧ club.handelaar false = false ∧ art6_119a_handelsovereenkomst true true club club = true := by decide

/-- Art. 6:193a lid 1 onder d: een handelspraktijk: gedrag of communicatie van een handelaar dat rechtstreeks verband houdt met verkoop of levering aan consumenten. -/
@[artikel "6:193a" 1]
def art6_193a_handelspraktijk (van : Partij) (voorHandelaar verbandMetVerkoop aanConsumenten : Bool) : Bool :=
  van.handelaar voorHandelaar && verbandMetVerkoop && aanConsumenten

/-- **Een onjuiste advertentie van een particulier is geen handelspraktijk, die van een ingehuurde influencer wel.** -/
theorem art6_193a_influencer : art6_193a_handelspraktijk ⟨true, false⟩ false true true = false ∧ art6_193a_handelspraktijk ⟨true, false⟩ true true true = true := by decide

/-! ## Waar en hoe de overeenkomst is gesloten (art. 6:230g) -/

/-- Hoe een handelaar en een consument tot hun overeenkomst kwamen. -/
@[artikel "6:230g" 1]
structure Sluiting where
  /-- Er is een georganiseerd systeem voor verkoop of dienstverlening op afstand. -/
  afstandssysteem : Bool := false
  /-- Bij het sluiten zijn beiden er persoonlijk. -/
  samenAanwezig : Bool := false
  /-- Het sluiten gebeurt met een middel voor communicatie op afstand, zoals een website of telefoon. -/
  opAfstandGesloten : Bool := false
  /-- Het sluiten gebeurt in de verkoopruimte van de handelaar. -/
  inVerkoopruimte : Bool := false
  /-- Vlak daarvoor is de consument buiten de verkoopruimte persoonlijk aangesproken, met beiden aanwezig. -/
  netAangesproken : Bool := false
  /-- Onder f 3°: tijdens een verkoopexcursie van de handelaar. -/
  excursie : Bool := false
  /-- Onder e, "tot en met het moment van het sluiten": ook daarvoor is niet uitsluitend op afstand gehandeld, zoals bij onderhandelen in de winkel. Of rondkijken in de winkel al telt, is een oordeel. -/
  eerderPersoonlijk : Bool := false
  /-- Onder f 1°, slot: de consument deed zijn aanbod buiten de verkoopruimte terwijl beiden er persoonlijk waren, ook als het sluiten later en anders gebeurde. -/
  aanbodSamenBuiten : Bool := false
  /-- Het sluiten gebeurt via een online-interface, zoals een website of app (art. 6:230oa lid 1 en 6:230w lid 2). -/
  viaOnlineInterface : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:230g lid 1 onder e: een overeenkomst op afstand: "tot en met het moment van het sluiten" is "uitsluitend" gebruikgemaakt van communicatie op afstand, dus ook bij het onderhandelen en het aanbod. -/
@[artikel "6:230g" 1]
def Sluiting.opAfstand (s : Sluiting) : Bool := s.afstandssysteem && !s.samenAanwezig && s.opAfstandGesloten && !s.netAangesproken && !s.eerderPersoonlijk && !s.aanbodSamenBuiten

/-- Art. 6:230g lid 1 onder f: een overeenkomst buiten de verkoopruimte: daar gesloten of door de consument aangeboden (1°), gesloten vlak nadat hij daar is aangesproken (2°), of tijdens een excursie (3°). -/
@[artikel "6:230g" 1]
def Sluiting.buitenVerkoopruimte (s : Sluiting) : Bool :=
  (s.samenAanwezig && !s.inVerkoopruimte) || s.aanbodSamenBuiten || ((s.inVerkoopruimte || s.opAfstandGesloten) && s.netAangesproken) || s.excursie

/-- **Aan de deur, in de webwinkel en in de winkel zijn drie verschillende dingen.** Wie op straat is aangesproken en daarna op zijn telefoon tekent, kocht niet op
afstand maar buiten de verkoopruimte. -/
theorem art6_230g_drieWegen : let deur : Sluiting := { samenAanwezig := true }
    let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }; let winkel : Sluiting := { samenAanwezig := true, inVerkoopruimte := true }
    (deur.opAfstand, deur.buitenVerkoopruimte) = (false, true) ∧ (web.opAfstand, web.buitenVerkoopruimte) = (true, false) ∧
    (winkel.opAfstand, winkel.buitenVerkoopruimte) = (false, false) ∧
    ({ web with netAangesproken := true }.opAfstand, { web with netAangesproken := true }.buitenVerkoopruimte) = (false, true) := by decide

/-- **Wie in de showroom over een keuken onderhandelt en thuis online tekent, kocht niet op afstand. Wie in zijn eigen huis, met de verkoper aan tafel, een bestelformulier tekent dat het bedrijf een week later per brief aanvaardt, kocht buiten de verkoopruimte.** -/
theorem art6_230g_vooraf : let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }
    ({ web with eerderPersoonlijk := true }.opAfstand, { web with eerderPersoonlijk := true }.buitenVerkoopruimte) = (false, false) ∧
    (({ opAfstandGesloten := true, aanbodSamenBuiten := true } : Sluiting).opAfstand, ({ opAfstandGesloten := true, aanbodSamenBuiten := true } : Sluiting).buitenVerkoopruimte) = (false, true) ∧
    ({ web with aanbodSamenBuiten := true }.opAfstand, { web with aanbodSamenBuiten := true }.buitenVerkoopruimte) = (false, true) := by decide

/-- Buiten een verkoopexcursie kan een overeenkomst niet allebei tegelijk zijn. -/
theorem art6_230g_nietBeide (s : Sluiting) (h : s.excursie = false) : (s.opAfstand && s.buitenVerkoopruimte) = false := by
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases i <;> simp_all [Sluiting.opAfstand, Sluiting.buitenVerkoopruimte]

end Wetgeving.BurgerlijkWetboek
