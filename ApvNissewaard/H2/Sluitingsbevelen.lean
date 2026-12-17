import ApvNissewaard.H2.Lokaal

namespace Apv.H2

/-- APV 2:38 lid 1: object, uitzonderingen en gronden voor gehele of gedeeltelijke sluiting. -/
def art2_38_lid1_kanSluiten (publiekGebouwOfErf perceelOfAndereRuimte seksinrichting
    alsWoningInGebruik openbareOrde overlast woonOfLeefklimaat : Prop) : Prop :=
  (publiekGebouwOfErf ∨ perceelOfAndereRuimte) ∧ ¬ seksinrichting ∧ ¬ alsWoningInGebruik ∧
    (openbareOrde ∨ overlast ∨ woonOfLeefklimaat)

/-- APV 2:38 lid 2: de sluiting werkt vanaf aanbrengen van het afschrift bij de toegang. -/
def art2_38_lid2_vanKracht (aangebracht : Option Tijdstip) (tijd : Tijdstip)
    (afgelopenOfOpgeheven : Prop) : Prop :=
  (∃ start, aangebracht = some start ∧ start ≤ tijd) ∧ ¬ afgelopenOfOpgeheven

/-- APV 2:38 lid 3: iedereen moet het aanbrengen en aangebracht blijven toelaten. -/
def art2_38_lid3_gedoogplicht (aanbrengenAfschrift sluitingVanKracht : Prop) : Prop :=
  aanbrengenAfschrift ∨ sluitingVanKracht

/-- APV 2:38 lid 4: bezoekers toelaten of laten verblijven tijdens de sluiting. -/
def art2_38_lid4_verboden (rechthebbendeOfBeheerder sluiting bezoekersToelatenOfLatenBlijven :
    Prop) : Prop :=
  rechthebbendeOfBeheerder ∧ sluiting ∧ bezoekersToelatenOfLatenBlijven

/-- APV 2:38 lid 6: opheffingsgronden. Lid 5 verwijst naar een vergunning die lid 3
niet bevat, zie de bevindingen. -/
def art2_38_lid6_kanOpheffen (aanvraagBelanghebbende voldoendeGaranties onbepaaldeDuur
    nieuweFeitenGevenAanleiding : Prop) : Prop :=
  aanvraagBelanghebbende ∧ voldoendeGaranties ∧
    (onbepaaldeDuur ∨ nieuweFeitenGevenAanleiding)

/-- APV 2:38a lid 1 a en b: rollen bij de bedrijfsmatige activiteit. -/
def art2_38a_lid1_exploitant (natuurlijkePersoonBestuurderOfVertegenwoordiger rekeningEnRisico :
    Prop) : Prop :=
  natuurlijkePersoonBestuurderOfVertegenwoordiger ∧ rekeningEnRisico

/-- APV 2:38a lid 1 b: de exploitant en andere natuurlijke personen die leidinggeven. -/
def art2_38a_lid1_leidinggevende (exploitant natuurlijkPersoonGeeftLeiding : Prop) : Prop :=
  exploitant ∨ natuurlijkPersoonGeeftLeiding

/-- APV 2:38a lid 1 c: bedrijf en uitgesloten categorieën. -/
def art2_38a_lid1_bedrijf (bedrijfsmatig publiekGebouwOfPerceel vergunningplichtigSeksbedrijf
    vergunningplichtigeHoreca coffeeshop woningInGebruik : Prop) : Prop :=
  bedrijfsmatig ∧ publiekGebouwOfPerceel ∧
    ¬ (vergunningplichtigSeksbedrijf ∨ vergunningplichtigeHoreca ∨ coffeeshop ∨ woningInGebruik)

/-- APV 2:38a lid 2: territoriale aanwijzing of gemeentebrede aanwijzing van een activiteit. -/
def art2_38a_lid2_kanAanwijzen (gebouwOfGebied plaatselijkeDrukOfErnstigeVrees
    gemeentebredeActiviteit drukDoorActiviteit : Prop) : Prop :=
  (gebouwOfGebied ∧ plaatselijkeDrukOfErnstigeVrees) ∨
    (gemeentebredeActiviteit ∧ drukDoorActiviteit)

/-- APV 2:38a lid 3: het territoriale besluit moet op de activiteit van toepassing zijn. -/
def art2_38a_lid3_verboden (bedrijfUitoefenenOfWijzigen toepasselijkeGebiedsaanwijzing
    aangewezenActiviteit vergunning : Prop) : Prop :=
  overtreding (bedrijfUitoefenenOfWijzigen ∧
    (toepasselijkeGebiedsaanwijzing ∨ aangewezenActiviteit)) vergunning

/-- APV 2:38a lid 4: aanvullende facultatieve weigeringsgronden. -/
def art2_38a_lid4_kanWeigeren (voorkomenStrafbareFeiten nadeligeLeefbaarheidOfDreiging
    slechtLevensgedrag verwachteAfwijkingAanvraag : Prop) : Prop :=
  voorkomenStrafbareFeiten ∨ nadeligeLeefbaarheidOfDreiging ∨ slechtLevensgedrag ∨
    verwachteAfwijkingAanvraag

/-- APV 2:38a lid 5: verplichte weigering wegens strijd met het omgevingsplan. -/
def art2_38a_lid5_moetWeigeren (vestigingStrijdig exploitatieStrijdig : Prop) : Prop :=
  vestigingStrijdig ∨ exploitatieStrijdig

/-- APV 2:38a leden 6 en 7: vorm, inhoud en eventueel verlangde aanvullende gegevens. -/
def art2_38a_lid6_volledig (doorExploitant vastgesteldFormulier activiteiten
    persoonsgegevensEnBsnVanAllen adresEnHandelsregisternummer
    aanvullendeGegevensVerlangd aanvullendeGegevens : Prop) : Prop :=
  doorExploitant ∧ vastgesteldFormulier ∧ activiteiten ∧ persoonsgegevensEnBsnVanAllen ∧
    adresEnHandelsregisternummer ∧ (aanvullendeGegevensVerlangd → aanvullendeGegevens)

/-- APV 2:38a lid 8 onder a–g: aanvullende intrekkings- of wijzigingsgronden. -/
def art2_38a_lid8_grond (aantastingOrdeOfDreiging nadeligeLeefbaarheidOfDreiging
    overtredingArtikel slechtLevensgedrag betrokkenNalatigOfGedogen
    strafbareFeiten afwijkingVergunning : Prop) : Prop :=
  aantastingOrdeOfDreiging ∨ nadeligeLeefbaarheidOfDreiging ∨ overtredingArtikel ∨
    slechtLevensgedrag ∨ betrokkenNalatigOfGedogen ∨ strafbareFeiten ∨ afwijkingVergunning

/-- APV 2:38a lid 9: sluiting bij strijd met lid 3 of een grond uit lid 8. -/
def art2_38a_lid9_kanSluiten
    (inStrijdGeexploiteerd : Prop)
    (aantastingOrdeOfDreiging nadeligeLeefbaarheidOfDreiging overtredingArtikel
    slechtLevensgedrag betrokkenNalatigOfGedogen strafbareFeiten afwijkingVergunning : Prop) : Prop :=
  inStrijdGeexploiteerd ∨ art2_38a_lid8_grond aantastingOrdeOfDreiging
    nadeligeLeefbaarheidOfDreiging overtredingArtikel slechtLevensgedrag
    betrokkenNalatigOfGedogen strafbareFeiten afwijkingVergunning

/-- APV 2:38a lid 10: betreden en verblijven bij een sluiting krachtens lid 9. -/
def art2_38a_lid10_verboden (sluitingLid9 betredenOfVerblijven schriftelijkeToestemming : Prop) : Prop :=
  overtreding (sluitingLid9 ∧ betredenOfVerblijven) schriftelijkeToestemming

/-- APV 2:38a lid 11: van rechtswege vervallen, met kalendertermijnen als feiten. -/
def art2_38a_lid11_vervalt (beeindigdOfOvergedragen zesMaandenNaOnherroepelijkZonderGebruik
    jaarOngebruikt overmacht : Prop) : Prop :=
  beeindigdOfOvergedragen ∨ zesMaandenNaOnherroepelijkZonderGebruik ∨ (jaarOngebruikt ∧ ¬ overmacht)

/-- APV 2:38a lid 12: een vermelde beheerder moet aanwezig zijn. -/
def art2_38a_lid12_verboden (geopendVoorBezoekers vermeldeBeheerderAanwezig : Prop) : Prop :=
  overtreding geopendVoorBezoekers vermeldeBeheerderAanwezig

/-- APV 2:38a lid 13: de exploitant en beheerder hebben een toezichtsplicht. -/
def art2_38a_lid13_toezichtplicht (exploitant beheerder : Prop) : Prop :=
  exploitant ∨ beheerder

/-- APV 2:38a lid 14: geen positieve fictieve beschikking. -/
def art2_38a_lid14_lexSilentioPositivo : Bool := false

end Apv.H2
